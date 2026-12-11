import SedenionicHopf.RestrictGaussianAverage

/-!
# Physical and frequency integrability of Gaussian localization

The physical L¹ mass as a function of the center is a convolution with
the unnormalized Gaussian. The Fourier integral is a convolution with
the modulated Fourier transform of the same Gaussian.
-/

namespace SedenionicHopf.RestrictPhysical

open MeasureTheory EuclideanWirtinger GaussianWindowNorms RestrictGaussian FourierPositive
open scoped Real FourierTransform Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ} {Φ : Source n → ℂ}

/-- Multiplication by the translated Gaussian preserves integrability. -/
theorem integrable (R : ℝ) (hi : Integrable Φ) (y : Source n) :
    Integrable (localize R Φ y) := by
  have hc : Continuous (fun x : Source n => (W R (x-y) : ℂ)) := by
    unfold W
    fun_prop
  refine hi.bdd_mul hc.aestronglyMeasurable ⟨1, fun x => ?_⟩
  rw [Complex.norm_real, W, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)

/-- Exact integral over all centers, in real dimension 2n. -/
theorem mass (hr : 0 < R) (hi : Integrable Φ) :
    Integrable (fun y => ∫ x, ‖localize R Φ y x‖) ∧
      (∫ y, ∫ x, ‖localize R Φ y x‖) = (R^2)^n * ∫ x, ‖Φ x‖ := by
  have hw : Integrable (W (n := n) R) := (gaussian (pow_pos hr 2)).1
  have hm : (∫ x : Source n, W R x) = (R ^ 2) ^ n := (gaussian (pow_pos hr 2)).2
  have he (y : Source n) : (∫ x, ‖localize R Φ y x‖) =
      ((fun x => ‖Φ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] W R) y := by
    rw [convolution_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [localize, norm_mul, Complex.norm_real, W, W,
      Real.norm_of_nonneg (Real.exp_nonneg _), norm_sub_rev x y, mul_comm]
  simp_rw [he]
  refine ⟨hi.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw, ?_⟩
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi.norm hw, hm, mul_comm]
  rfl

/-- For each center, the Fourier transform is the convolution of the
original spectrum with the Gaussian spectrum modulated by the center. -/
theorem spectrum (hr : 0 < R) (hi : Integrable Φ) (y : Source n) :
    𝓕 (localize R Φ y) = 𝓕 Φ ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun η => phase (-y) η * 𝓕 (fun x : Source n => (W R x : ℂ)) η) := by
  funext ξ
  obtain ⟨hc, ht⟩ := regularity hr hi ξ
  have he := ht.fourier_inversion (spectrum_integrable hr hi ξ) (hc.continuousAt (x := y))
  refine he.symm.trans ?_
  rw [Real.fourierIntegralInv_eq, convolution_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ ξ]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [center_fourier hr hi, Circle.smul_def, smul_eq_mul, sub_add_eq_sub_sub,
    sub_self, zero_sub, GaussianWindowFourier.fourier hr, GaussianWindowFourier.fourier hr,
    norm_neg, phase, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm y η]
  ring

/-- Gaussian localization preserves L¹ integrability of the spectrum. -/
theorem fourier_integrable (hr : 0 < R) (hi : Integrable Φ) (hf : Integrable (𝓕 Φ))
    (y : Source n) : Integrable (𝓕 (localize R Φ y)) := by
  rw [spectrum hr hi]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_phase_mul (-y) (GaussianDensityDifference.integrable_fourier_window n hr))

end
end SedenionicHopf.RestrictPhysical
