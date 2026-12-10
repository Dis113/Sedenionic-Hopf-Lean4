import SedenionicHopf.ShellScalarMultiplier

/-!
# Lower comparison of the scalar Fourier energy

An adjustable quadratic estimate transfers the uncorrected multiplier
from the reference spectrum to the actual spectrum. The correction is
nonnegative, so the comparison is uniform over all orders of truncation.
-/

namespace SedenionicHopf.ShellScalarComparison

open MeasureTheory FourierPositive FourierScaling GaussianCorrection ShellScalarMultiplier
open scoped Real FourierTransform

noncomputable section

private theorem young (w b : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖w‖ ^ 2 ≤ ‖b‖ ^ 2 + (η * ‖w‖ ^ 2 + ‖b - w‖ ^ 2 / η) := by
  have h1 : ‖w‖ - ‖b‖ ≤ ‖b - w‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
  have h2 : 2 * ‖w‖ * ‖b - w‖ ≤ η * ‖w‖ ^ 2 + ‖b - w‖ ^ 2 / η := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hη]
    linarith only [sq_nonneg (η * ‖w‖ - ‖b - w‖)]
  linarith only [sq_nonneg (‖w‖ - ‖b‖), mul_le_mul_of_nonneg_left h1 (norm_nonneg w), h2]

private theorem comparison {η A H p c y : ℝ} (hη : 0 < η)
    (hp : 0 ≤ p) (hh : p ≤ H) (ha : A - c * y ≤ p) (w b : ℂ) :
    (A - H * η) * ‖w‖ ^ 2 - c * (y * ‖w‖ ^ 2) - H / η * ‖b - w‖ ^ 2 ≤ p * ‖b‖ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖w‖)
  have h2 := mul_le_mul_of_nonneg_left (young w b hη) hp
  have h3 := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ η * ‖w‖ ^ 2 + ‖b - w‖ ^ 2 / η by positivity)
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith only [h1,h2,h3]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {a : SchwartzMap V ℂ} {R lam η : ℝ}

theorem pointwise (ha : HasNonnegativeFourier a) (har : ∀ x, (a x).im = 0)
    (hlam : 0 < lam) (hR : 0 < R) (hη : 0 < η) (k : ℕ) (ξ : V) (w b : ℂ) :
    R ^ Module.finrank ℝ V * (((𝓕 a 0).re - mass a * η) * ‖w‖ ^ 2 -
      (second a * R ^ 2) * (‖ξ‖ ^ 2 * ‖w‖ ^ 2) - mass a / η * ‖b - w‖ ^ 2) ≤
      (𝓕 (corrected (dilate a R hR) lam k) ξ).re * ‖b‖ ^ 2 := by
  have hq := quadratic har (R • ξ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, ← mul_assoc] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (corrected_lower ha hlam hR k ξ) (sq_nonneg _))
  rw [mul_assoc (R ^ Module.finrank ℝ V)]
  exact mul_le_mul_of_nonneg_left (comparison hη (ha _).2 (upper a _) hq w b) (by positivity)

theorem integrable (φ : SchwartzMap V ℂ) {g : V → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => (𝓕 φ ξ).re * ‖𝓕 g ξ‖ ^ 2) := by
  have hi := (spectral_quadratic_integrable φ hg).re
  simpa only [transform_volume, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] using hi

/-- Integrated lower estimate in terms of the reference mass, its second
moment and the squared distance of the Fourier transforms. -/
theorem lower (ha : HasNonnegativeFourier a) (har : ∀ x, (a x).im = 0)
    (hlam : 0 < lam) (hR : 0 < R) (hη : 0 < η) (k : ℕ)
    {w g : V → ℂ} (hg : Integrable g) (hw : Integrable (fun ξ => ‖w ξ‖ ^ 2))
    (hm : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖w ξ‖ ^ 2))
    (hd : Integrable (fun ξ => ‖𝓕 g ξ - w ξ‖ ^ 2)) :
    R ^ Module.finrank ℝ V * (((𝓕 a 0).re - mass a * η) * (∫ ξ, ‖w ξ‖ ^ 2) -
      (second a * R ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖w ξ‖ ^ 2) -
      mass a / η * (∫ ξ, ‖𝓕 g ξ - w ξ‖ ^ 2)) ≤
      ∫ ξ, (𝓕 (corrected (dilate a R hR) lam k) ξ).re * ‖𝓕 g ξ‖ ^ 2 := by
  let A := (𝓕 a 0).re - mass a * η
  let C := second a * R ^ 2
  have hf := hw.const_mul A
  have hf' := hm.const_mul C
  have hi := hd.const_mul (mass a / η)
  have h := integral_mono (((hf.sub' hf').sub' hi).const_mul (R ^ Module.finrank ℝ V))
    (integrable (corrected (dilate a R hR) lam k) hg)
    (fun ξ => pointwise ha har hlam hR hη k ξ (w ξ) (𝓕 g ξ))
  rw [integral_const_mul, integral_sub (hf.sub' hf') hi, integral_sub hf hf',
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

end
end SedenionicHopf.ShellScalarComparison
