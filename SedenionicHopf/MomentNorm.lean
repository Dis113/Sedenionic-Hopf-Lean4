import SedenionicHopf.QuadraticPadding
import SedenionicHopf.LocalMetricInput

/-!
# Normalized planar errors in Corollary 20.20

Put the probability measure on the disk before taking the Lᵖ norm.
The extended norm at infinity equals the ordinary supremum on the disk
for a holomorphic map. The quadratic case uses the exact cost of 20.2.
-/

namespace SedenionicHopf.MomentNorm

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic MetricDiscrepancy
  BallAverages
open scoped Topology ENNReal Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {d : ℕ} {p q : ℝ≥0∞} {T : ℝ}
  {f : Source 1 → Projectivization ℂ (Source d)}

def disk (z : E) (r : ℝ) : Measure E :=
  (volume (ball z r))⁻¹ • volume.restrict (ball z r)

theorem probability (z : E) (ht : 0 < T) : IsProbabilityMeasure (disk z T) := by
  refine ⟨?_⟩
  rw [disk, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume z ht).ne' measure_ball_lt_top.ne

def localError (p : ℝ≥0∞) (f : E → Projectivization ℂ (Source d)) (z : E) (T : ℝ) :=
  eLpNorm (hs f) p (disk z T)

theorem mono (hpq : p ≤ q) (ht : 0 < T) (hf : ∀ x, HasHolomorphicLiftAt f x) (z : E) :
    localError p f z T ≤ localError q f z T := by
  letI := probability z ht
  have hc : Continuous (hs f) :=
    continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => hf x))
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq hc.aestronglyMeasurable

theorem uniform {C : ℝ} (ht : 0 < T) (h : ∀ x, hs f x ≤ C) (p : ℝ≥0∞) (z : E) :
    localError p f z T ≤ ENNReal.ofReal C := by
  letI := probability z ht
  have he : ∀ᵐ x ∂disk z T, ‖hs f x‖ ≤ C :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hs_nonneg _ _)] using h x
  simpa only [localError,measure_univ,ENNReal.one_rpow,one_mul] using
    (eLpNorm_le_of_ae_bound (p := p) he)

theorem two (f : E → Projectivization ℂ (Source d)) (z : E) (T : ℝ) :
    localError 2 f z T = QuadraticBall.rms f z T := by
  rw [localError, disk, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    lintegral_smul_measure, smul_eq_mul, mul_comm, ← div_eq_mul_inv, QuadraticBall.rms]
  simp only [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (hs_nonneg _ _), ENNReal.rpow_ofNat, ENNReal.ofReal_pow (hs_nonneg _ _)]

theorem one (hf : ∀ x, HasHolomorphicLiftAt f x) (z : E) (T : ℝ) :
    localError 1 f z T =
      (∫⁻ y in ball z T, ENNReal.ofReal |ProjectiveMetric.projectiveDeficit f y|) /
        volume (ball z T) := by
  rw [localError, disk, eLpNorm_one_eq_lintegral_enorm, lintegral_smul_measure, smul_eq_mul,
    mul_comm, ← div_eq_mul_inv]
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hs_nonneg _ _),
    LocalMetricInput.hs_one (hf _), abs_abs]

/-- On a disk of positive radius the null sets agree with those of
restricted volume. Continuity upgrades the essential inequality at
infinity to a bound at every point of the open disk. -/
theorem infinity (hf : ∀ x, HasHolomorphicLiftAt f x) (z : E) :
    localError ⊤ f z T =
      ⨆ x ∈ ball z T, ENNReal.ofReal |ProjectiveMetric.projectiveDeficit f x| := by
  let g := fun x => ‖hs f x‖ₑ
  have he (x : E) : ENNReal.ofReal |ProjectiveMetric.projectiveDeficit f x| = g x := by
    rw [← LocalMetricInput.hs_one (hf x), show g x = ‖hs f x‖ₑ from rfl,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (hs_nonneg _ _)]
  simp_rw [he]
  rw [localError,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  let a := essSup g (disk z T)
  have hvol : (volume (ball z T))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne
  refine le_antisymm (essSup_le_of_ae_le _ ?_) ?_
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · have hc : Continuous (hs f) :=
      continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => hf x))
    have hg : Continuous g := hc.enorm
    have hle : ∀ᵐ x ∂disk z T, g x ≤ a := ae_le_essSup
    have hh : (fun x => min (g x) a) =ᵐ[volume.restrict (ball z T)] g :=
      ((Measure.ae_smul_measure_iff hvol).mp hle).mono fun x hx => min_eq_left hx
    have hall := Measure.eqOn_open_of_ae_eq hh isOpen_ball
      (hg.min continuous_const).continuousOn hg.continuousOn
    exact iSup_le fun x => iSup_le fun hx => min_eq_left_iff.mp (hall hx)

end
end SedenionicHopf.MomentNorm
