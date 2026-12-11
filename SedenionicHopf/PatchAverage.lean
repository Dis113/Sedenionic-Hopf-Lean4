import SedenionicHopf.PatchWeight
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted averages from uniform local mass bounds

Integrate the product of the density at x and the weight at y over
pairs less than R apart. The local mass bound controls the x integral,
and comparison on each ball controls the y integral from below.
-/

namespace SedenionicHopf.PatchAverage

open MeasureTheory Metric PatchWeight

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative density with mass at most A on every radius-R ball
has weighted mass at most a fixed multiple of A, uniformly in R. -/
theorem weighted (μ : Measure E) [Measure.IsAddHaarMeasure μ] {m : ℕ}
    (hm : Module.finrank ℝ E < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {R A : ℝ}, 0 < R → 0 ≤ A →
      ∀ f : E → ℝ, Integrable f μ → (∀ x, 0 ≤ f x) →
      (∀ p, (∫ x in ball p R, f x ∂μ) ≤ A) → ∀ z : E,
        (∫ x, f x * weight m R z x ∂μ) ≤ D * A := by
  classical
  obtain ⟨L, hL, hm'⟩ := PatchWeight.mass μ hm
  refine ⟨2 ^ m * L, by positivity, ?_⟩
  intro R A hR _ f hf hn ha z
  obtain ⟨hw, hw'⟩ := hm' hR z
  have hv : 0 < μ.real (ball (0 : E) R) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) hR).ne' measure_ball_lt_top.ne
  have hfw : Integrable (fun x => f x * weight m R z x) μ := by
    refine hf.mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hn x) (PatchWeight.nonneg m hR z x))]
    exact mul_le_of_le_one_right (hn x) (PatchWeight.le_one m hR z x)
  let S : Set (E × E) := {p | p.2 ∈ ball p.1 R}
  have hs : MeasurableSet S := by
    change MeasurableSet {p : E × E | dist p.2 p.1 < R}
    exact measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  let k := fun x y => S.indicator (fun p => f p.1 * weight m R z p.2) (x, y)
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := (hf.mul_prod hw).indicator hs
  have lower (x : E) : μ.real (ball (0 : E) R) * (f x * weight m R z x) ≤
      2 ^ m * ∫ y, k x y ∂μ := by
    have he : k x = (ball x R).indicator (fun y => f x * weight m R z y) := by
      funext y
      simp only [k, S, Set.indicator, Set.mem_setOf_eq]
    rw [he, integral_indicator measurableSet_ball, ← integral_const_mul]
    calc
      _ = ∫ _y in ball x R, f x * weight m R z x ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_ball_center μ x R]
      _ ≤ _ := by
        refine setIntegral_mono_on (integrableOn_const.mpr (.inr measure_ball_lt_top))
          (((hw.const_mul (f x)).const_mul ((2 : ℝ) ^ m)).integrableOn)
          measurableSet_ball ?_
        intro y hy
        rw [mul_left_comm ((2 : ℝ) ^ m)]
        exact mul_le_mul_of_nonneg_left (PatchWeight.compare m hR z hy) (hn x)
  have upper (y : E) : (∫ x, k x y ∂μ) ≤ A * weight m R z y := by
    have he : (fun x => k x y) = (ball y R).indicator (fun x => f x * weight m R z y) := by
      funext x
      simp only [k, S, Set.indicator, Set.mem_setOf_eq, mem_ball, dist_comm y x]
    rw [he, integral_indicator measurableSet_ball, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (ha y) (PatchWeight.nonneg m hR z y)
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ 2 ^ m * ∫ x, ∫ y, k x y ∂μ ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (hfw.const_mul _) (hk.integral_prod_left.const_mul _) lower
    _ = 2 ^ m * ∫ y, ∫ x, k x y ∂μ ∂μ := by rw [integral_integral_swap (f := k) hk]
    _ ≤ 2 ^ m * ∫ y, A * weight m R z y ∂μ :=
      mul_le_mul_of_nonneg_left (integral_mono hk.integral_prod_right (hw.const_mul A) upper)
        (by positivity)
    _ = _ := by rw [integral_const_mul, hw']; ring

end

end SedenionicHopf.PatchAverage
