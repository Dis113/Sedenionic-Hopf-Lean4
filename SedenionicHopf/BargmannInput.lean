import SedenionicHopf.Chapter20LocalReduction
import SedenionicHopf.Chapter20MatrixMass

/-!
# From the controlled lift to an integrable Bargmann input

The logarithmic error of the lift gives a numerical weighted norm
bound on its open domain. This also proves coordinate integrability
without regularity at the boundary and supplies the input for 20.9a.
-/

namespace SedenionicHopf.BargmannInput

open MeasureTheory Metric Set Filter EuclideanWirtinger BargmannLift
  ControlledHolomorphicGauge GaussianCorrelationConsequences
open scoped Real ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T ε : ℝ}

/-- Local conditions on the homogeneous representative from Lemma 20.8. -/
def Good (T ε : ℝ) (G : Source n → Source d) : Prop :=
  DifferentiableOn ℂ G (ball 0 T) ∧ (∀ z ∈ ball (0 : Source n) T, G z ≠ 0) ∧
    ∀ z ∈ ball (0 : Source n) T, |potentialError G z| ≤ ε

def weightedNorm (G : Source n → Source d) (z : Source n) : ℝ :=
  ‖G z‖ * Real.exp (-π * ‖z‖ ^ 2 / 2)

theorem weightedNorm_sq {z : Source n} (hz : G z ≠ 0) :
    weightedNorm G z ^ 2 = Real.exp (potentialError G z) := by
  rw [weightedNorm, mul_pow, ← Real.exp_nat_mul, potentialError, sub_eq_add_neg,
    Real.exp_add, Real.exp_log (pow_pos (norm_pos_iff.mpr hz) 2)]
  congr 2
  push_cast
  ring

theorem weighted_le (hg : Good T ε G) (hε : ε ≤ 1) {z : Source n} (hz : z ∈ ball (0 : Source n) T) :
    weightedNorm G z ≤ 2 := by
  have h := (hg.2.2 z hz).trans hε
  have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  have hv : potentialError G z ^ 2 ≤ 1 :=
    (sq_le_sq.mpr (by simpa using h : |potentialError G z| ≤ |(1 : ℝ)|)).trans_eq (one_pow _)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [weightedNorm_sq (hg.2.1 z hz)]
  linarith [(abs_le.mp h).2]

theorem integrable (hg : Good T ε G) (hε : ε ≤ 1) (j : Fin d) :
    Integrable (fun w => G w j) (ballMeasure T) := by
  have hc : ContinuousOn (fun w => G w j) (ball 0 T) :=
    (EuclideanSpace.proj j : Source d →L[ℂ] ℂ).continuous.comp_continuousOn hg.1.continuousOn
  have hi : IntegrableOn (fun _ : Source n => 2 * Real.exp (π * T ^ 2 / 2)) (ball 0 T) :=
    integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  refine (PiLp.norm_apply_le _ _).trans ?_
  have h := weighted_le hg hε hw
  rw [weightedNorm, neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv] at h
  apply ((div_le_iff₀ (Real.exp_pos _)).mp h).trans
  have hw' := mem_ball_zero_iff.mp hw
  gcongr

theorem smooth (hg : Good T ε G) : ContDiffOn ℝ ∞ (potentialError G) (ball 0 T) :=
  Chapter20CauchyGauge.contDiffOn_potentialError
    (FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn isOpen_ball hg.1) hg.2.1 _

theorem dim (n : ℕ) : Module.finrank ℝ (Source n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- The coordinate field is exactly the one used in 20.9 and 20.9a. -/
def field (T : ℝ) (G : Source n → Source d) :=
  lift (ComplexStructure.canonical n) T (fun w j => G w j)

theorem weighted_extension (hg : Good T ε G) (hε : ε ≤ 1) (x : Source n) :
    weightedNorm (fun y => toEuclidean (field T G y)) x ≤ (2 : ℝ) ^ n * 2 := by
  apply weighted_norm_lift_le (ComplexStructure.canonical n) n (dim n)
    (G := fun w j => G w j) (integrable hg hε) (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  exact weighted_le hg hε hw

/-- The improved deconvolved mass bound instantiated with M = 2. -/
theorem spectral_bound (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) {S : ℝ} (hS : 1 ≤ S) :
    let lam := 1 + (S ^ 2)⁻¹
    (∫ ξ, ‖deconvolved lam (field T G) ξ‖ ^ 2) ≤
      (4 * lam ^ 3) ^ n * 2 ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
  have hb : ∀ᵐ w ∂ballMeasure (V := Source n) T, weightedNorm G w ≤ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact weighted_le hg hε hw
  exact (BargmannWindowMass.window_deconvolved_norm_sq_integral_le
    (ComplexStructure.canonical n) n (dim n) (G := fun w j => G w j)
    (integrable hg hε) hT.le (by norm_num : (0 : ℝ) ≤ 2) hb hS).1

end
end SedenionicHopf.BargmannInput
