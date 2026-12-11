import SedenionicHopf.MomentKernel
import SedenionicHopf.MeanStep

/-!
# One localized trace step in Lᵖ

The L¹ kernel constants are the same at each depth and for all real
exponents p ≥ 1. Only the inverse Fourier witness carries an Lᵖ cost.
-/

namespace SedenionicHopf.MomentStep

open MeasureTheory EuclideanWirtinger MomentAlgebra MeanSymbol MeanMultiplier Metric
open scoped Real FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {p R K T b A : ℝ} {U v : Source n → ℝ}

private theorem shrink {a : ℝ} {g : Source n → ℂ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Bound p g A) : Bound p (fun ξ => (a : ℂ) * g ξ) A :=
  MomentAlgebra.weaken (MomentAlgebra.scale a ha h)
    (mul_le_of_le_one_left (MomentAlgebra.nonneg h) ha')

theorem step (hp : 1 ≤ p) (hR : 1 ≤ R) (hk : Kernels n K R)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T))
    (ht : Bound p (𝓕 (trace U v)) A)
    (h1 : ∀ u : Source n, ‖u‖ ≤ 1 → Bound p (localized R (hat (D u U) v)) b)
    (h2 : ∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      Bound p (localized R (hat (D u (D w U)) v)) b) :
    Bound p (localized R (hat U v)) (K * A + MeanStep.factor n K * b) := by
  have hr := zero_lt_one.trans_le hR
  have hr' := inv_le_one_of_one_le₀ hR
  have h (i : Axis n) := MomentAlgebra.add hp
    (shrink (by positivity) hr'
      (MomentKernel.mul hp (hk.2.2.2 i) (h1 (axis i) (axis_norm i))))
    (shrink (sq_nonneg R⁻¹) (pow_le_one₀ (by positivity) hr')
      (MomentKernel.mul hp hk.2.2.1 (h2 (axis i) (axis i) (axis_norm i) (axis_norm i))))
  rw [funext (MeanFrequency.expand hr hU hv)]
  exact MomentAlgebra.weaken
    (MomentAlgebra.add hp (MomentKernel.mul hp hk.2.1 ht) (MomentAlgebra.sum hp h))
    (le_of_eq (by unfold MeanStep.factor; ring))

end
end SedenionicHopf.MomentStep
