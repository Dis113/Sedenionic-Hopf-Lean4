import SedenionicHopf.Chapter20FourierTransfer
import SedenionicHopf.CapacityAllDimensions

/-!
# Consequences of the Fourier transfer theorem for all target dimensions

The explicit large-dimension coefficient in Theorem 20.5 may be enlarged
to cover all d ≥ 1 in the capacity estimate. The leading coefficient is
unchanged. The local assertion on individual balls retains its original
large-dimension threshold.
-/

namespace SedenionicHopf.Chapter20CapacityBounds

open Filter MeasureTheory
open EuclideanWirtinger ExponentialAbsorption ProjectiveCapacity FourierTestMargin
  Chapter20FourierTransfer Chapter20LocalGap
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The capacity bound with the original test exponent for every d ≥ 1. -/
theorem fourier_bound_all_dimensions {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → let Q := dimensionScale n d
      0 < 1 - capacity n d ∧
        -Real.log (1 - capacity n d) ≤ exponent a * Q + C * Real.sqrt (Q * Real.log Q) :=
  CapacityAllDimensions.all_dimensions n (exponent_pos ha h0) (correction_pos n _)
    (eventually_capacity_bound ha h0 haReal haSign)

/-- An unconditional strict capacity gap in every positive complex source
dimension and every positive target dimension, using the elementary test. -/
theorem capacity_lt_one (n d : ℕ) [NeZero n] : capacity n d < 1 := by
  have hg := (elementary_capacity_bound n).mono (fun _ h => h.1)
  exact sub_pos.mp (CapacityAllDimensions.gap_pos n hg d)

/-- An unconditional choice of leading coefficient, uniform in d. -/
theorem elementary_all_dimensions (n : ℕ) [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → let Q := dimensionScale n d
      0 < 1 - capacity n d ∧ -Real.log (1 - capacity n d) ≤
        (((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2) * Q + C * Real.sqrt (Q * Real.log Q) :=
  CapacityAllDimensions.all_dimensions n (show
    0 < elementaryExponent n by unfold elementaryExponent; positivity)
    (correction_pos n _) (elementary_capacity_bound n)

/-- In the planar case the elementary test has leading coefficient two. -/
theorem planar_all_dimensions :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      0 < 1 - capacity 1 d ∧ -Real.log (1 - capacity 1 d) ≤
        2 * (d : ℝ) + C * Real.sqrt ((d : ℝ) * Real.log d) := by
  have h := elementary_all_dimensions 1
  norm_num [dimensionScale, Real.rpow_two] at h ⊢
  exact h

end
end SedenionicHopf.Chapter20CapacityBounds
