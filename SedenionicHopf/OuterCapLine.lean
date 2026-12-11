import SedenionicHopf.OuterCap
import SedenionicHopf.PacketKernelShift

/-!
# Comparing packet energies along a line

Translations along the packet direction do not change the transverse
coordinate. The resulting growth in the longitudinal coordinate is
absorbed by the window at the observation point.
-/

namespace SedenionicHopf.OuterCapLine

open MeasureTheory Filter EuclideanWirtinger Packet PacketTube PacketConvolution
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private PacketKernelShift.compare PacketKernelShift.triangle from SedenionicHopf.PacketKernelShift
open private OuterCap.integrable_weight from SedenionicHopf.OuterCap

variable {M R : ℝ} {θ : Source 1} {a : Source 1 → ℝ}

private theorem pointwise (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (x y : Source 1)
    (hl : ⟪x-y,J θ⟫ = 0) (z : Source 1) :
    tube R θ (x-z) ≤ (1+‖x-y‖/R)^12 * tube R θ (y-z) := by
  have hr := zero_lt_one.trans_le hR
  have ht := PacketKernelShift.triangle hR θ (y-z) (x-z)
  rw [show y-z-(x-z) = -(x-y) by abel] at ht
  have hs : weight R 1 θ (-(x-y)) ≤ 1 + ‖x-y‖/R := by
    rw [weight, inner_neg_left, inner_neg_left, hl, neg_zero, abs_zero,
      zero_div, add_zero, abs_neg]
    have hb := abs_real_inner_le_norm (x-y) θ
    rw [hθ, mul_one] at hb
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hb hr.le)
  apply PacketKernelShift.compare hR
  have hm := mul_le_mul_of_nonneg_left (one_le hR le_rfl θ (x-z))
    (show 0 ≤ ‖x-y‖/R by positivity)
  linarith only [ht, hs, hm]

private theorem compare (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (hn : ∀ z, 0 ≤ a z)
    (x y : Source 1) (hl : ⟪x-y,J θ⟫ = 0)
    (hi : Integrable fun z => tube R θ (y-z) * a z) :
    conv (tube R θ) a x ≤ (1+‖x-y‖/R)^12 * conv (tube R θ) a y := by
  rw [conv, conv, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun z => mul_nonneg (tube_nonneg hR _ _) (hn z))
    (hi.const_mul _) (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pointwise hR hθ x y hl z) (hn z)

/-- Positive tube averages of any nonnegative integrable density grow at
most polynomially along the packet direction. -/
theorem along (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (ha : Integrable a) (hn : ∀ z, 0 ≤ a z)
    (x y : Source 1) (hl : ⟪x-y,J θ⟫ = 0) :
    conv (tube R θ) a x ≤ (1+‖x-y‖/R)^12 * conv (tube R θ) a y := by
  refine compare hR hθ hn x y hl ?_
  refine ha.bdd_mul ((continuous_tube hR θ).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable ⟨1, fun z => ?_⟩
  change ‖tube R θ (y-z)‖ ≤ 1
  rw [Real.norm_of_nonneg (tube_nonneg hR _ _)]
  exact tube_le hR _ _

private theorem window {L : ℝ} (hR : 0 < R) {χ : Source 1 → ℝ}
    (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) (y x x' : Source 1) :
    (1+‖x-x'‖/R)^12 * χ (R⁻¹ • (x-y))^2 ≤ L * (1+‖x'-y‖/R)^12 := by
  have ht := div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub x y x') hR.le
  rw [add_div, norm_sub_rev y x'] at ht
  have hb : 1+‖x-x'‖/R ≤ (1+‖x-y‖/R) * (1+‖x'-y‖/R) := by
    have hn : 0 ≤ ‖x-y‖/R * (‖x'-y‖/R) := by positivity
    linarith only [ht,hn]
  have hc := hχ (R⁻¹ • (x-y))
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_eq_div] at hc
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 12)
    (sq_nonneg _)).trans ?_
  rw [mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- A windowed inverse transform at any point on the line is dominated
by the weighted tube average at every other point on that line. -/
theorem windowed (hM : 0 ≤ M) {L : ℝ} {χ : Source 1 → ℝ}
    (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ f : Source 1 → ℂ, Integrable f → (∀ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ y x x' : Source 1, ⟪x-x',J θ⟫ = 0 →
      χ (R⁻¹ • (x-y))^2 * ‖𝓕⁻ f x‖^2 ≤
        C * (1+‖x'-y‖/R)^12 * conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2) x' := by
  obtain ⟨K,hK,hb⟩ := OuterCap.bound hM
  refine ⟨K * max L 1, mul_pos hK (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro R hR r θ hθ f hf hs y x x' hl
  let a (z : Source 1) := ‖𝓕⁻ f z‖^2
  have hn (z) : 0 ≤ a z := sq_nonneg _
  have hi : Integrable fun z => tube R θ (x'-z) * a z := by
    have ht := OuterCap.integrable_weight hf hR (PacketTube.bound hR hθ).1 x'
    simpa only [sub_sub_cancel, a] using ht.comp_sub_left x'
  have hw := window (zero_lt_one.trans_le hR)
    (fun z => (hχ z).trans (le_max_left L 1)) y x x'
  have hc := (hb hR r θ hθ f hf hs x).trans
    (mul_le_mul_of_nonneg_left (compare hR hθ hn x x' hl hi) hK.le)
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  have hb' := PacketConvolution.nonneg (tube_nonneg hR θ) hn x'
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hK.le) hb').trans_eq ?_)
  · ring
  · change _ = _ * conv (tube R θ) a x'
    ring

end
end SedenionicHopf.OuterCapLine
