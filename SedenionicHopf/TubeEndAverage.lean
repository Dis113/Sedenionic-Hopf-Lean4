import SedenionicHopf.TubeSumConvolution
import SedenionicHopf.TubeEndKernelShift

/-!
# Preserving packet bounds under averaging
-/

namespace SedenionicHopf.TubeEndAverage

open MeasureTheory Metric Filter EuclideanWirtinger Tube TubeMass TubeSumConvolution
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- A nonnegative kernel bounded by a packet tube may average a pointwise
packet estimate. The center stays fixed and the same tube controls the result. -/
theorem bound {n : ℕ} {R C B : ℝ} {θ s : Source n} {u a g : Source n → ℝ}
    (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : Integrable a) (han : ∀ z, 0 ≤ a z) (hg : ∀ z, 0 ≤ g z) (hu : ∀ z, 0 ≤ u z)
    (hg' : ∀ z, g z ≤ B * tube R θ z)
    (hu' : ∀ z, u z ≤ C * conv (fun t => tube R θ (t+s)) a z) (x : Source n) :
    conv g u x ≤ B*C*(2^(Tube.order n+1)*mass n) * conv (fun t => tube R θ (t+s)) a x := by
  let p (t : Source n) := tube R θ (t+s)
  have hp : Integrable p := (TubeMass.bound hR hθ).1.comp_add_right s
  have hc : Continuous p := (continuous_tube hR θ).comp (continuous_id.add continuous_const)
  have ht (y : Source n) : ‖tube R θ (x-y)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (tube_nonneg hR _ _)]
    exact tube_le hR _ _
  have h := test (f := fun y => tube R θ (x-y)) hp ha
    ((continuous_tube hR θ).comp (continuous_const.sub continuous_id)).measurable ht
  have hi : Integrable fun z => p (x-z) * a z := by
    refine ha.bdd_mul (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      ⟨1, fun z => ?_⟩
    change ‖tube R θ (x-z+s)‖ ≤ 1
    rw [Real.norm_of_nonneg (tube_nonneg hR _ _)]
    exact tube_le hR _ _
  calc
    _ ≤ ∫ y, B*C * (tube R θ (x-y) * conv p a y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hg _) (hu _))
        (h.1.const_mul _) (Eventually.of_forall fun y => ?_)
      exact (mul_le_mul (hg' (x-y)) (hu' y) (hu y) (mul_nonneg hB (tube_nonneg hR _ _))).trans_eq
        (by change B * tube R θ (x-y) * (C * conv p a y) = _; ring)
    _ = B*C * (∫ z, a z * ∫ y, tube R θ (x-y)*p (y-z)) := by
      rw [integral_const_mul, h.2.2]
    _ ≤ B*C * ((2^(Tube.order n+1)*mass n) * conv p a x) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB hC)
      rw [conv, ← integral_const_mul]
      apply integral_mono h.2.1 (hi.const_mul _)
      intro z
      change a z * (∫ y, tube R θ (x-y) * p (y-z)) ≤ (2^(Tube.order n+1) * mass n) * (p (x-z) * a z)
      rw [mul_comm (p _), mul_left_comm (2^(Tube.order n+1) * mass n)]
      apply mul_le_mul_of_nonneg_left _ (han z)
      refine le_trans (le_of_eq ?_) (TubeEndKernelShift.self hR hθ (x-z+s))
      rw [← integral_sub_left_eq_self (fun y => tube R θ (x-y)*p (y-z)) volume x]
      apply integral_congr_ae
      filter_upwards with y
      simp only [p, sub_sub_cancel, show x-y-z+s = x-z+s-y by abel]
    _ = _ := by rw [← mul_assoc]

end
end SedenionicHopf.TubeEndAverage
