import SedenionicHopf.SphereWindow
import SedenionicHopf.TubeStability
import SedenionicHopf.TubeEndKernelShift
import SedenionicHopf.TubeGeometry

/-!
# Comparing the tube average along lines in Theorem 20.19

For each line parallel to θ evaluate the tube average at the point
whose longitudinal coordinate agrees with the center y of the window.
This gives a bounded measurable majorant constant along each line.
Comparing in the opposite direction gives the weight required for the
logarithmic moment.
-/

namespace SedenionicHopf.SphereAlong

open MeasureTheory EuclideanWirtinger Tube HopfCapChart SphereWindow
open TubeStability (average)
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private TubeEndKernelShift.compare TubeEndKernelShift.triangle from SedenionicHopf.TubeEndKernelShift
open private TubeStability.weighted from SedenionicHopf.TubeStability
open private HopfCapChart.proj from SedenionicHopf.HopfCapChart

variable {n : ℕ} {R : ℝ} {θ : Source n}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem kernel (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (x y : E)
    (hl : transverse θ x = transverse θ y) (z : E) :
    tube R θ (x-z) ≤ bracket R y x ^ (Tube.order n) * tube R θ (y-z) := by
  have hr := zero_lt_one.trans_le hR
  have ht := TubeEndKernelShift.triangle hR θ (y-z) (x-z)
  rw [show y-z-(x-z) = y-x by abel] at ht
  have hs : weight R 1 θ (y-x) ≤ 1 + ‖x-y‖/R := by
    rw [weight, TubeGeometry.sub, hl, sub_self, norm_zero, zero_div, add_zero]
    have hb := abs_real_inner_le_norm (y-x) θ
    rw [hθ, mul_one, norm_sub_rev] at hb
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb hr.le)
  apply TubeEndKernelShift.compare hR
  have hm := mul_le_mul_of_nonneg_left (one_le hR le_rfl θ (x-z))
    (show 0 ≤ ‖x-y‖/R by positivity)
  unfold bracket
  linarith only [ht,hs,hm]

/-- The full longitudinal exponent is preserved along the line. -/
theorem along (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (a : L²) (x y : E)
    (hl : transverse θ x = transverse θ y) :
    average R a θ x ≤ bracket R y x ^ (Tube.order n) * average R a θ y := by
  unfold TubeStability.average TubeSumConvolution.conv
  rw [← integral_const_mul]
  refine integral_mono (TubeStability.weighted hR a θ x)
    ((TubeStability.weighted hR a θ y).const_mul _) fun z => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel hR hθ x y hl z) (sq_nonneg _)

/-- One majorant works at all points of each line, using exactly the
window decay constant L. The cutoff itself need not be measurable here. -/
theorem majorant (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (a : L²) {χ : E → ℝ} {L : ℝ}
    (hχ : ∀ z, (1+‖z‖)^(Tube.order n) * χ z ^ 2 ≤ L) (y : E) :
    ∃ p : E → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∃ K : ℝ, ∀ x, p x ≤ K) ∧
      (∀ x, p (transverse θ x) = p x) ∧
      (∀ x, χ (scaled R y x)^2 * average R a θ x ≤ p x) ∧
      ∀ x, p x ≤ L * bracket R y x ^ (Tube.order n) * average R a θ x := by
  let P (x : E) := ⟪y,θ⟫ • θ + transverse θ x
  have hr := zero_lt_one.trans_le hR
  have hL : 0 ≤ L := le_trans (by positivity) (hχ 0)
  have hP (x : E) : transverse θ (P x) = transverse θ x :=
    HopfCapChart.proj hθ _ x
  have hg (x : E) : bracket R (P x) x ≤ bracket R y x := by
    have he : x - P x = ⟪x-y,θ⟫ • θ := by
      rw [inner_sub_left, sub_smul]
      unfold P transverse
      abel
    have hb := abs_real_inner_le_norm (x-y) θ
    rw [hθ, mul_one] at hb
    rw [bracket, bracket, he, norm_smul, hθ, mul_one, Real.norm_eq_abs]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb hr.le)
  have hu (x : E) := pow_le_pow_left₀ (zero_le_one.trans (one hr (P x) x))
    (hg x) (Tube.order n)
  refine ⟨fun x => L * average R a θ (P x), ?_, fun x =>
    mul_nonneg hL (TubeStability.nonneg hR _ _ _), ?_, ?_, ?_, ?_⟩
  · have hm : Continuous P := by unfold P transverse; fun_prop
    exact measurable_const.mul ((TubeStability.measurable hR a θ).comp hm.measurable)
  · refine ⟨L * (∫ z, ‖a z‖ ^ 2), fun x => mul_le_mul_of_nonneg_left ?_ hL⟩
    have h := TubeSumConvolution.upper (Lp.memLp a).norm.integrable_sq (fun _ => sq_nonneg _)
      (tube_le hR θ) (tube_nonneg hR θ) (P x)
    rwa [one_mul] at h
  · intro x
    have ht : transverse θ (transverse θ x) = transverse θ x := by
      simpa only [zero_smul, zero_add] using HopfCapChart.proj hθ 0 x
    simp only [P, ht]
  · intro x
    have hc := hχ (scaled R y x)
    rw [scaled_norm hr] at hc
    refine (mul_le_mul_of_nonneg_left (along hR hθ a x (P x) (hP x).symm)
      (sq_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm (χ _ ^ 2)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)).trans hc)
      (TubeStability.nonneg hR _ _ _)
  · intro x
    have hc := along hR hθ a (P x) x (hP x)
    rw [show bracket R x (P x) = bracket R (P x) x by rw [bracket,bracket,norm_sub_rev]] at hc
    rw [mul_assoc L]
    exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right
      (hu x) (TubeStability.nonneg hR _ _ _))) hL

end
end SedenionicHopf.SphereAlong
