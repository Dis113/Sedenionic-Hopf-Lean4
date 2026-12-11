import SedenionicHopf.RestrictGaussian
import SedenionicHopf.GaussianDensityDifference
import SedenionicHopf.ParsevalL1
import Mathlib.Analysis.Convolution

/-!
# Averaging the localized Fourier energy

At fixed frequency the windowed transform is a convolution in the center.
Its Fourier transform in that variable is the product of a shifted copy
of the original spectrum and the Fourier transform of the Gaussian.
-/

namespace SedenionicHopf.RestrictGaussian

open MeasureTheory EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform RealInnerProductSpace Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ} {Φ : Source n → ℂ}

private theorem window_integrable (hr : 0 < R) :
    Integrable (fun x : Source n => (W R x : ℂ)) :=
  (gaussian (n := n) (sq_pos_of_pos hr)).1.ofReal

private theorem window_convolution (R : ℝ) (Φ : Source n → ℂ) (ξ : Source n) :
    (fun y => 𝓕 (localize R Φ y) ξ) =
      ((fun x => Real.fourierChar (-⟪x,ξ⟫) • Φ x) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x => (W R x : ℂ))) := by
  funext y
  rw [Real.fourierIntegral_eq, convolution_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [localize, W, norm_sub_rev x y, Circle.smul_def, smul_eq_mul]
  ring

/-- At a fixed frequency the windowed transform is continuous and integrable in its center. -/
theorem regularity (hr : 0 < R) (hf : Integrable Φ) (ξ : Source n) :
    Continuous (fun y => 𝓕 (localize R Φ y) ξ) ∧
    Integrable (fun y => 𝓕 (localize R Φ y) ξ) := by
  have hbc : BddAbove (Set.range (fun x : Source n => ‖(W R x : ℂ)‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, W, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
      (sq_nonneg _))
  have hcont : Continuous (fun x : Source n => (W R x : ℂ)) := by
    unfold W
    fun_prop
  have hm := (Real.fourierIntegral_convergent_iff ξ).mpr hf
  rw [window_convolution]
  exact ⟨hbc.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hm hcont,
    hm.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (window_integrable hr)⟩

/-- Fourier transform in the center variable. The frequency of the original
signal is shifted by the fixed test frequency. -/
theorem center_fourier (hr : 0 < R) (hf : Integrable Φ) (ξ η : Source n) :
    𝓕 (fun y => 𝓕 (localize R Φ y) ξ) η =
      𝓕 Φ (ξ + η) * 𝓕 (fun x : Source n => (W R x : ℂ)) η := by
  rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq Φ,
    Real.fourierIntegral_eq (fun x : Source n => (W R x : ℂ))]
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    ((Real.fourierIntegral_convergent_iff (ξ+η)).mpr hf)
    ((Real.fourierIntegral_convergent_iff η).mpr (window_integrable hr)))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Real.fourierIntegral_eq, convolution_mul, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : -⟪x,ξ+η⟫ + -⟪y-x,η⟫ = -⟪y,η⟫ + -⟪x,ξ⟫ := by
    rw [inner_add_right, inner_sub_left]
    ring
  have he := congrArg (fun u => (Real.fourierChar u : ℂ)) h
  simp only [Real.fourierChar.map_add_eq_mul, Circle.coe_mul] at he
  simp only [localize, W, norm_sub_rev x y, Circle.smul_def, smul_eq_mul]
  linear_combination -Φ x * (Real.exp (-π * ‖y - x‖ ^ 2 / R ^ 2) : ℂ) * he

/-- The spectrum in the center variable is integrable by Gaussian decay. -/
theorem spectrum_integrable (hr : 0 < R) (hf : Integrable Φ) (ξ : Source n) :
    Integrable (𝓕 (fun y => 𝓕 (localize R Φ y) ξ)) := by
  have h := GaussianDensityDifference.integrable_fourier_window n hr
  refine (h.norm.const_mul (∫ x, ‖Φ x‖)).mono'
    (FourierPositive.continuous_transform (regularity hr hf ξ).2).aestronglyMeasurable ?_
  filter_upwards with η
  rw [center_fourier hr hf, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (FourierPositive.norm_transform_le volume Φ (ξ + η)) (norm_nonneg _)

/-- Equation `capaverage33`. Averaging the localized Fourier energy in the
center variable gives the convolution with the squared Gaussian spectrum. -/
theorem average (hr : 0 < R) (hf : Integrable Φ) (ξ : Source n) :
    Integrable (fun y => ‖𝓕 (localize R Φ y) ξ‖^2) ∧
    (∫ y, ‖𝓕 (localize R Φ y) ξ‖^2) =
      ∫ η, ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖^2 * ‖𝓕 Φ η‖^2 := by
  obtain ⟨hc, hi⟩ := regularity hr hf ξ
  have hs := spectrum_integrable hr hf ξ
  refine ⟨ParsevalL1.integrable_norm_sq hc hi hs, ?_⟩
  refine (ParsevalL1.integral_norm_sq_eq hc hi hs).trans ?_
  conv_rhs => rw [← integral_add_left_eq_self _ ξ]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [center_fourier hr hf, norm_mul, mul_pow, mul_comm, GaussianWindowFourier.norm_sq hr,
    GaussianWindowFourier.norm_sq hr, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]

end
end SedenionicHopf.RestrictGaussian
