import SedenionicHopf.MomentAlgebra
import SedenionicHopf.MeanMultiplier

/-!
# L¹ kernels acting on Lᵖ inverse Fourier witnesses

Split the kernel between two factors in Hölder's inequality with
weights 1 − 1/p and 1/p. Tonelli and translation invariance then
give Young's inequality, including the endpoint p = 1.
-/

namespace SedenionicHopf.MomentKernel

open MeasureTheory EuclideanWirtinger MomentAlgebra MeanMultiplier
open scoped Real ENNReal FourierTransform Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {f g : Source n → ℂ} {p A B : ℝ}

private theorem split (hp : 1 ≤ p) (a b : ℝ≥0∞) :
    a * b = a ^ (1 - p⁻¹) * (a * b ^ p) ^ p⁻¹ := by
  have hp' := zero_lt_one.trans_le hp
  have hi := (inv_pos.mpr hp').le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hi, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp'.ne',
    ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) hi, sub_add_cancel, ENNReal.rpow_one]

private theorem pointwise (hp : 1 ≤ p) (hf : Integrable f) (hg : Integrable g)
    (x : Source n) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ₑ ^ p ≤
      (∫⁻ y, ‖f y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ * ‖g (x-y)‖ₑ ^ p := by
  have hp' := zero_lt_one.trans_le hp
  have hm : AEMeasurable (fun y => ‖g (x-y)‖ₑ) volume :=
    hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  have ha := hf.aestronglyMeasurable.enorm
  have hh := ENNReal.lintegral_mul_norm_pow_le ha (ha.mul (hm.pow_const p))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) (inv_pos.mpr hp').le (sub_add_cancel _ _)
  rw [convolution_mul]
  refine (ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans
    (le_trans (le_of_eq ?_) hh)) hp'.le).trans_eq ?_
  · apply lintegral_congr
    intro y
    rw [enorm_mul]
    exact split hp _ _
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one,
      show (1-p⁻¹)*p = p-1 by rw [sub_mul,one_mul,inv_mul_cancel₀ hp'.ne']]

/-- Young's inequality for a single integrable complex kernel. -/
theorem young (hp : 1 ≤ p) (hf : Integrable f) (hg : Integrable g) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (∫ y, ‖f y‖) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp' := zero_lt_one.trans_le hp
  have hi := (inv_pos.mpr hp').le
  have hz := ENNReal.ofReal_ne_zero_iff.mpr hp'
  let F := fun x y => ‖f y‖ₑ * ‖g (x-y)‖ₑ ^ p
  have ha := hf.aestronglyMeasurable.enorm
  have hb := hg.aestronglyMeasurable.enorm
  have hm : AEMeasurable (Function.uncurry F) (volume.prod volume) :=
    (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      ((hb.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).pow_const p)
  have hs : (∫⁻ x, ∫⁻ y, F x y) = (∫⁻ y, ‖f y‖ₑ) * ∫⁻ x, ‖g x‖ₑ ^ p := by
    rw [lintegral_lintegral_swap hm, ← lintegral_mul_const'' _ ha]
    apply lintegral_congr
    intro y
    unfold F
    rw [lintegral_const_mul' _ _ enorm_ne_top,
      lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ p) y]
  rw [eLpNorm_eq_lintegral_rpow_enorm hz ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm hz ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le, one_div, ofReal_integral_norm_eq_lintegral_enorm hf]
  refine (ENNReal.rpow_le_rpow (lintegral_mono (pointwise hp hf hg)) hi).trans_eq ?_
  have he (c : ℝ≥0∞) : c ^ (p-1) * c = c ^ p := by
    have h := ENNReal.rpow_add_of_nonneg (x := c) (p-1) 1 (sub_nonneg.mpr hp) zero_le_one
    rw [sub_add_cancel, ENNReal.rpow_one] at h
    exact h.symm
  rw [lintegral_const_mul'' _ hm.lintegral_prod_right, hs, ← mul_assoc, he,
    ENNReal.mul_rpow_of_nonneg _ _ hi, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp'.ne',
    ENNReal.rpow_one]

open private MeanKernel.convolution_fourier from SedenionicHopf.MeanKernel

/-- The L¹ multiplier cost is unchanged at every real exponent p ≥ 1. -/
theorem mul (hp : 1 ≤ p) (hf : MeanNorm.Bound f A) (hg : Bound p g B) :
    Bound p (fun ξ => f ξ * g ξ) (A * B) := by
  obtain ⟨F,hF,rfl,hA⟩ := hf
  obtain ⟨G,hG,rfl,hB,hb⟩ := hg
  have ha : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hA
  refine ⟨_,hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG,
    funext (MeanKernel.convolution_fourier hF hG),?_,mul_nonneg ha hb⟩
  rw [ENNReal.ofReal_mul ha]
  exact (young hp hF hG).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) hB)

theorem localize {R K : ℝ} (hp : 1 ≤ p) (hk : Kernels n K R) (hg : Bound p g A) :
    Bound p (localized R g) (R ^ 2 * (K * A)) :=
  MomentAlgebra.scale _ (sq_nonneg R) (mul hp hk.1 hg)

end
end SedenionicHopf.MomentKernel
