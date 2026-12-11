import SedenionicHopf.MeanNorm
import SedenionicHopf.FourierScaling
import Mathlib.Analysis.Convolution

/-!
# Uniform L¹ kernels for smooth compactly supported multipliers

Modulation commutes with convolution. Hence products of Fourier transforms
of integrable functions have integrable representatives with the product
bound. Dilation of a fixed smooth symbol preserves the L¹ norm of its
inverse transform.
-/

namespace SedenionicHopf.MeanKernel

open MeasureTheory EuclideanWirtinger MeanNorm
open scoped Real FourierTransform ContDiff Convolution RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {f g : Source n → ℂ} {A B : ℝ}

private theorem modulate (f g : Source n → ℂ) (ξ x : Source n) :
    Real.fourierChar (-⟪x,ξ⟫) • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x =
      ((fun y => Real.fourierChar (-⟪y,ξ⟫) • f y) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun y => Real.fourierChar (-⟪y,ξ⟫) • g y)) x := by
  rw [convolution_mul, convolution_mul, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : -⟪x,ξ⟫ = -⟪y,ξ⟫ + -⟪x-y,ξ⟫ := by rw [inner_sub_left]; ring
  simp only [h, Real.fourierChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul]
  ring

private theorem convolution_fourier (hf : Integrable f) (hg : Integrable g) (ξ : Source n) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ := by
  simp only [Real.fourierIntegral_eq, modulate]
  exact integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg)

private theorem convolution_bound (hf : Integrable f) (hg : Integrable g) :
    (∫ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖) ≤
      (∫ x, ‖f x‖) * ∫ x, ‖g x‖ := by
  refine (integral_mono (hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).norm
    (hf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.norm) ?_).trans_eq
    (integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm hg.norm)
  intro x
  simp only [convolution_mul]
  simpa only [norm_mul] using norm_integral_le_integral_norm (fun y => f y * g (x - y))

/-- The L¹ cost of a product of multipliers is at most the product of the costs. -/
theorem mul (hf : Bound f A) (hg : Bound g B) : Bound (fun ξ => f ξ * g ξ) (A * B) := by
  obtain ⟨F,hF,rfl,hA⟩ := hf
  obtain ⟨G,hG,rfl,hB⟩ := hg
  have hg0 : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun _ => norm_nonneg _
  have ha : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hA
  exact ⟨_, hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG,
    funext (convolution_fourier hF hG), (convolution_bound hF hG).trans
      (mul_le_mul hA hB hg0 ha)⟩

private theorem schwartz {m : Source n → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ∃ a : SchwartzMap (Source n) ℂ, 𝓕 a = m := by
  have hd (k j : ℕ) : ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j m x‖ ≤ C := by
    have h : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ j m x‖) :=
      (continuous_id.norm.pow k).mul
        (hm.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm
    have hs : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ j m x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) j).norm.mul_left
    obtain ⟨C,hC⟩ := IsCompact.bddAbove_image hs h.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ j m x‖)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · exact (image_eq_zero_of_nmem_tsupport hx).le.trans (le_max_right _ _)
  obtain ⟨a,ha⟩ := (SchwartzMap.fourierTransformCLE ℂ).surjective
    (⟨m,hm,hd⟩ : SchwartzMap (Source n) ℂ)
  exact ⟨a,congrArg (fun b : SchwartzMap (Source n) ℂ => (b : Source n → ℂ)) ha⟩

/-- The same kernel cost works at every positive frequency scale. -/
theorem dilate {m : Source n → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → Bound (fun ξ => m (R⁻¹ • ξ)) K := by
  obtain ⟨a,rfl⟩ := schwartz hm hc
  refine ⟨∫ x, ‖a x‖,integral_nonneg (fun _ => norm_nonneg _),fun R hR => ?_⟩
  let b := FourierScaling.dilate a R⁻¹ (inv_pos.mpr hR)
  let c := (R⁻¹) ^ Module.finrank ℝ (Source n)
  have hc0 : 0 < c := by unfold c; positivity
  refine ⟨fun x => c⁻¹ • b x,b.integrable.smul c⁻¹,?_,?_⟩
  · funext ξ
    have h : 𝓕 (fun x => c⁻¹ • b x) ξ = c⁻¹ • 𝓕 b ξ := by
      simp only [Real.fourierIntegral_eq, ← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun x => smul_comm _ _ _)
    rw [h, show 𝓕 b ξ = c • 𝓕 a (R⁻¹ • ξ) from
      FourierScaling.fourier_dilate a R⁻¹ (inv_pos.mpr hR) ξ, inv_smul_smul₀ hc0.ne']
  · have h : (∫ x, ‖b x‖) = c * ∫ x, ‖a x‖ :=
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖a x‖) (inv_pos.mpr hR).le
    simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc0).le]
    rw [integral_const_mul,h,inv_mul_cancel_left₀ hc0.ne']

end
end SedenionicHopf.MeanKernel
