import SedenionicHopf.BallAverages
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Relative overlap of Euclidean balls

The smaller concentric ball of radius `T - dist c₁ c₂` lies inside the
intersection of the two radius-`T` balls. Euclidean volume scaling and
Bernoulli's inequality give a linear bound for the relative lost volume.
The weighted integral consequence controls the boundary error by the
first absolute moment of a function, with no Fourier hypotheses.
-/

namespace SedenionicHopf.BallOverlap

open MeasureTheory Metric Set
open BallAverages

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Actual intersection volume, normalized by the first ball's volume. -/
def ballOverlapRatio (T : ℝ) (c₁ c₂ : V) : ℝ :=
  volume.real (ball c₁ T ∩ ball c₂ T) / volume.real (ball c₁ T)

theorem ballOverlapRatio_nonneg (T : ℝ) (c₁ c₂ : V) :
    0 ≤ ballOverlapRatio T c₁ c₂ :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem ballOverlapRatio_le_one (c₁ c₂ : V) {T : ℝ} (hT : 0 < T) :
    ballOverlapRatio T c₁ c₂ ≤ 1 := by
  apply (div_le_one (volume_real_ball_pos c₁ hT)).mpr
  exact measureReal_mono inter_subset_left measure_ball_lt_top.ne

/-- The smaller concentric ball is inside the intersection. -/
theorem inner_ball_subset_inter {W : Type*} [PseudoMetricSpace W] (c₁ c₂ : W) (T : ℝ) :
    ball c₁ (T - dist c₁ c₂) ⊆ ball c₁ T ∩ ball c₂ T := by
  intro x hx
  have hx' := mem_ball.mp hx
  constructor
  · exact mem_ball.mpr (lt_of_lt_of_le hx' (sub_le_self T dist_nonneg))
  · apply mem_ball.mpr
    have htriangle := dist_triangle x c₁ c₂
    linarith

/-- Relative lost volume is at most dimension times relative displacement. -/
theorem ballOverlapRatio_loss_le [Nontrivial V] (c₁ c₂ : V) {T : ℝ} (hT : 0 < T) :
    1 - ballOverlapRatio T c₁ c₂ ≤
      (Module.finrank ℝ V : ℝ) * dist c₁ c₂ / T := by
  have hvol := volume_real_ball_pos c₁ hT
  have hUnit := volume_real_ball_pos (0 : V) (by norm_num : (0 : ℝ) < 1)
  by_cases hdist : dist c₁ c₂ ≤ T
  · have hInner : volume.real (ball c₁ (T - dist c₁ c₂)) ≤
        volume.real (ball c₁ T ∩ ball c₂ T) :=
      measureReal_mono (inner_ball_subset_inter c₁ c₂ T)
        (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    have hRatio : ((T - dist c₁ c₂) / T) ^ Module.finrank ℝ V ≤
        ballOverlapRatio T c₁ c₂ := by
      calc
        _ = volume.real (ball c₁ (T - dist c₁ c₂)) / volume.real (ball c₁ T) := by
          rw [volume_real_ball_eq c₁ (sub_nonneg.mpr hdist),
            volume_real_ball_eq c₁ hT.le, div_pow]
          field_simp [hUnit.ne', hT.ne']
          ring
        _ ≤ _ := div_le_div_of_nonneg_right hInner hvol.le
    have ht : dist c₁ c₂ / T ≤ 1 := (div_le_one hT).mpr hdist
    have hBern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(dist c₁ c₂ / T))
      (Module.finrank ℝ V)
    have hBern' : 1 - (Module.finrank ℝ V : ℝ) * dist c₁ c₂ / T ≤
        ((T - dist c₁ c₂) / T) ^ Module.finrank ℝ V := by
      simpa [sub_div, hT.ne', mul_div_assoc] using hBern
    linarith
  · have hm : (1 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Module.finrank_pos (R := ℝ) (M := V)))
    have ht : 1 ≤ dist c₁ c₂ / T := (le_div_iff₀ hT).mpr (by linarith)
    calc
      1 - ballOverlapRatio T c₁ c₂ ≤ 1 := by
        linarith [ballOverlapRatio_nonneg T c₁ c₂]
      _ ≤ (Module.finrank ℝ V : ℝ) := hm
      _ ≤ (Module.finrank ℝ V : ℝ) * (dist c₁ c₂ / T) := by
        simpa using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Module.finrank ℝ V : ℝ))
      _ = _ := by ring

/-- Both sides of the actual relative-volume estimate. -/
theorem ballOverlapRatio_loss_bounds [Nontrivial V] (c₁ c₂ : V) {T : ℝ} (hT : 0 < T) :
    0 ≤ 1 - ballOverlapRatio T c₁ c₂ ∧
      1 - ballOverlapRatio T c₁ c₂ ≤ (Module.finrank ℝ V : ℝ) * dist c₁ c₂ / T :=
  ⟨sub_nonneg.mpr (ballOverlapRatio_le_one c₁ c₂ hT), ballOverlapRatio_loss_le c₁ c₂ hT⟩

/-- For `U = ball 0 T`, this is the ratio `|U ∩ (U-z)| / |U|`. -/
def overlapRatio (T : ℝ) (z : V) : ℝ := ballOverlapRatio T 0 (-z)

theorem overlapRatio_nonneg (T : ℝ) (z : V) : 0 ≤ overlapRatio T z :=
  ballOverlapRatio_nonneg T 0 (-z)

theorem overlapRatio_le_one {T : ℝ} (hT : 0 < T) (z : V) : overlapRatio T z ≤ 1 :=
  ballOverlapRatio_le_one 0 (-z) hT

theorem overlapRatio_loss_le [Nontrivial V] {T : ℝ} (hT : 0 < T) (z : V) :
    1 - overlapRatio T z ≤ (Module.finrank ℝ V : ℝ) * ‖z‖ / T := by
  simpa [overlapRatio, dist_zero_left] using ballOverlapRatio_loss_le (0 : V) (-z) hT

/-- Measurability follows from the volume of measurable sections of the
actual set of pairs; it is not an extra assumption on the overlap. -/
theorem measurable_ballOverlapRatio (T : ℝ) (c : V) :
    Measurable (ballOverlapRatio T c : V → ℝ) := by
  let S : Set (V × V) := {p | p.2 ∈ ball c T ∧ p.2 ∈ ball p.1 T}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : V × V | dist p.2 c < T ∧ dist p.2 p.1 < T}
    exact (measurableSet_lt (measurable_snd.dist measurable_const) measurable_const).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have hSections (z : V) : Prod.mk z ⁻¹' S = ball c T ∩ ball z T := by
    ext x
    rfl
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure V)) hS
  simp_rw [hSections] at hm
  simpa [ballOverlapRatio, measureReal_def] using
    hm.ennreal_toReal.div_const (volume.real (ball c T))

theorem measurable_overlapRatio (T : ℝ) : Measurable (overlapRatio (V := V) T) :=
  (measurable_ballOverlapRatio T 0).comp measurable_neg

theorem integrable_mul_overlapRatio {a : V → ℝ} (ha : Integrable a)
    {T : ℝ} (hT : 0 < T) (R : ℝ) :
    Integrable (fun v => a v * overlapRatio T (R • v)) := by
  have hm : Measurable (fun v : V => overlapRatio T (R • v)) :=
    (measurable_overlapRatio T).comp (continuous_id.const_smul R).measurable
  have hb : ∀ᵐ v : V, ‖overlapRatio T (R • v)‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (overlapRatio_nonneg T (R • v))]
      exact overlapRatio_le_one hT (R • v)
  simpa [mul_comm] using ha.bdd_mul' hm.aestronglyMeasurable hb

/-- The weighted boundary error is controlled by the first absolute moment,
with the exact dimension and radius factors. -/
theorem weighted_overlap_error [Nontrivial V] {a : V → ℝ} (ha : Integrable a)
    (hMoment : Integrable (fun v => ‖v‖ * |a v|))
    {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R) :
    |(∫ v, a v * overlapRatio T (R • v)) - ∫ v, a v| ≤
      ((Module.finrank ℝ V : ℝ) * R / T) * (∫ v, ‖v‖ * |a v|) := by
  have hWeighted := integrable_mul_overlapRatio ha hT R
  have hBound (v : V) :
      ‖a v * overlapRatio T (R • v) - a v‖ ≤
        ((Module.finrank ℝ V : ℝ) * R / T) * (‖v‖ * |a v|) := by
    have hLoss := overlapRatio_loss_le hT (R • v)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR] at hLoss
    have hNonneg : 0 ≤ 1 - overlapRatio T (R • v) :=
      sub_nonneg.mpr (overlapRatio_le_one hT (R • v))
    calc
      _ = |a v| * (1 - overlapRatio T (R • v)) := by
        rw [← mul_sub_one, Real.norm_eq_abs, abs_mul, abs_sub_comm,
          abs_of_nonneg hNonneg]
      _ ≤ |a v| * ((Module.finrank ℝ V : ℝ) * (R * ‖v‖) / T) :=
        mul_le_mul_of_nonneg_left hLoss (abs_nonneg _)
      _ = _ := by ring
  have hIntegral := norm_integral_le_of_norm_le
    (hMoment.const_mul ((Module.finrank ℝ V : ℝ) * R / T))
    (Filter.Eventually.of_forall hBound)
  simpa only [Real.norm_eq_abs, integral_sub hWeighted ha, integral_const_mul] using hIntegral

end
end SedenionicHopf.BallOverlap
