import SedenionicHopf.FourierPositive

/-!
# Parseval from integrable Fourier inversion

For a continuous function whose function and Fourier transform are integrable,
the quadratic identity follows directly from Fourier inversion and Fubini.
The statements concern Mathlib's literal Fourier integral.
-/

namespace SedenionicHopf.ParsevalL1

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Parseval for continuous `L¹` functions with integrable Fourier transform. -/
theorem integral_norm_sq_eq {f : V → ℂ} (hc : Continuous f)
    (hf : Integrable f) (hhat : Integrable (𝓕 f)) :
    (∫ x, ‖f x‖ ^ 2) = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
  have h := FourierPositive.integral_inverse_mul_conj hf hhat
  rw [hc.fourier_inversion hf hhat] at h
  simp only [FourierPositive.transform_volume, Complex.mul_conj',
    ← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- Absolute integrability of the spectral square, obtained from the `L¹` bound
for the Fourier transform, rather than imposed as a Parseval hypothesis. -/
theorem integrable_fourier_norm_sq {f : V → ℂ}
    (hf : Integrable f) (hhat : Integrable (𝓕 f)) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
  apply (hhat.norm.mul_const (∫ x, ‖f x‖)).mono'
    ((FourierPositive.continuous_transform hf).norm.pow 2).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_left
    (FourierPositive.norm_transform_le volume f ξ) (norm_nonneg _)

/-- Absolute integrability of the spatial square follows from inversion and
the two `L¹` assumptions. -/
theorem integrable_norm_sq {f : V → ℂ} (hc : Continuous f)
    (hf : Integrable f) (hhat : Integrable (𝓕 f)) :
    Integrable (fun x => ‖f x‖ ^ 2) := by
  apply (hf.norm.mul_const (∫ ξ, ‖𝓕 f ξ‖)).mono'
    (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hInv : f x = ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • 𝓕 f ξ := by
    simpa only [Real.fourierIntegralInv_eq] using
      (hf.fourier_inversion hhat hc.continuousAt (v := x)).symm
  rw [hInv]
  calc
    ‖∫ ξ, Real.fourierChar ⟪ξ, x⟫ • 𝓕 f ξ‖ ≤
        ∫ ξ, ‖Real.fourierChar ⟪ξ, x⟫ • 𝓕 f ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖𝓕 f ξ‖ := by simp only [Circle.norm_smul]

end SedenionicHopf.ParsevalL1
