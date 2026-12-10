import SedenionicHopf.GaussianWindowNorms
import SedenionicHopf.GaussianFourierTest

/-!
# The Gaussian spectral window in Section 20

In real dimension `2*n` the density obtained by squaring and normalizing
the Fourier transform of `W S` has second moment exactly `n / (2*π*S^2)`.
The calculation uses the Fourier transform of a quadratic times a Gaussian
at frequency zero.
-/

namespace SedenionicHopf.GaussianWindowFourier

open MeasureTheory EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {S : ℝ}

private theorem hdim (n : ℕ) : Module.finrank ℝ (Source n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- The Fourier transform of the actual window, in cycles per unit length. -/
theorem fourier (hS : 0 < S) (ξ : Source n) :
    𝓕 (fun x : Source n => (W S x : ℂ)) ξ =
      (((S ^ 2) ^ n * Real.exp (-π * S ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have he : (fun x : Source n => (W S x : ℂ)) =
      GaussianFourierTest.gaussian ((π / S ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [GaussianFourierTest.gaussian_real, W]
    congr 2
    ring
  have hb : 0 < ((π / S ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [he, GaussianFourierTest.fourier_gaussian n (hdim n) hb]
  push_cast
  rw [show (π : ℂ) / (π / (S : ℂ) ^ 2) = (S : ℂ) ^ 2 by field_simp,
    show -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (π / (S : ℂ) ^ 2) =
      -π * (S : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 by field_simp; ring]

/-- The spectral energy of the window is again a Gaussian. -/
theorem norm_sq (hS : 0 < S) (ξ : Source n) :
    ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2 =
      ((S ^ 2) ^ n) ^ 2 * Real.exp (-(2 * π * S ^ 2) * ‖ξ‖ ^ 2) := by
  rw [fourier hS, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem integral_weighted {b : ℝ} (hb : 0 < b) :
    (∫ ξ : Source n, ‖ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2)) =
      (π / b) ^ n * ((n : ℝ) / b) := by
  have h := GaussianFourierTest.fourier_sq_gaussian n (hdim n)
    (b := (b : ℂ)) hb (0 : Source n)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [Real.fourierIntegral_eq, GaussianFourierTest.gaussian_real] using h

private theorem mass_factor (hS : 0 < S) :
    ((S ^ 2) ^ n) ^ 2 * (π / (2 * π * S ^ 2)) ^ n = (S ^ 2 / 2) ^ n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  congr 1
  field_simp
  ring

/-- The total spectral energy is the window volume `V`. -/
theorem mass (n : ℕ) (hS : 0 < S) :
    Integrable (fun ξ : Source n => ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ∧
      (∫ ξ : Source n, ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) =
        (S ^ 2 / 2) ^ n := by
  have hb : 0 < 2 * π * S ^ 2 := by positivity
  simp_rw [norm_sq hS]
  refine ⟨(GaussianFourierTest.integrable_real_gaussian hb).const_mul _, ?_⟩
  have hd : (Module.finrank ℝ (Source n) / 2 : ℝ) = (n : ℝ) := by
    rw [hdim]; push_cast; ring
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hd,
    Real.rpow_natCast, mass_factor hS]

/-- The exact second moment before normalization. -/
theorem second_moment (n : ℕ) (hS : 0 < S) :
    Integrable (fun ξ : Source n =>
      ‖ξ‖ ^ 2 * ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ∧
      (∫ ξ : Source n, ‖ξ‖ ^ 2 * ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) =
        (n : ℝ) / (2 * π * S ^ 2) * (S ^ 2 / 2) ^ n := by
  have hb : 0 < 2 * π * S ^ 2 := by positivity
  simp_rw [norm_sq hS, mul_left_comm (_ ^ 2) (((S ^ 2) ^ n) ^ 2) (Real.exp _)]
  refine ⟨(GaussianFourierTest.integrable_sq_real_gaussian hb).const_mul _, ?_⟩
  rw [integral_const_mul, integral_weighted hb, ← mul_assoc, mass_factor hS, mul_comm]

/-- The probability density `|𝓕(W S)|² / V` used in the frequency average. -/
def spectralDensity (S : ℝ) (ξ : Source n) : ℝ :=
  ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2 / (S ^ 2 / 2) ^ n

theorem nonneg (S : ℝ) (ξ : Source n) : 0 ≤ spectralDensity S ξ := by
  unfold spectralDensity
  positivity

/-- Unit mass of the normalized spectral window. -/
theorem normalized_mass (n : ℕ) (hS : 0 < S) :
    Integrable (spectralDensity S : Source n → ℝ) ∧
      (∫ ξ : Source n, spectralDensity S ξ) = 1 := by
  unfold spectralDensity
  refine ⟨(mass n hS).1.div_const _, ?_⟩
  rw [integral_div, (mass n hS).2, div_self (by positivity)]

/-- Sharp form of the `O_n(S⁻²)` bound in Section 20. -/
theorem normalized_second_moment (n : ℕ) (hS : 0 < S) :
    Integrable (fun ξ : Source n => ‖ξ‖ ^ 2 * spectralDensity S ξ) ∧
      (∫ ξ : Source n, ‖ξ‖ ^ 2 * spectralDensity S ξ) = (n : ℝ) / (2 * π * S ^ 2) := by
  simp_rw [spectralDensity, ← mul_div_assoc]
  refine ⟨(second_moment n hS).1.div_const _, ?_⟩
  rw [integral_div, (second_moment n hS).2, mul_div_cancel_right₀ _ (by positivity)]

end

end SedenionicHopf.GaussianWindowFourier
