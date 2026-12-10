import SedenionicHopf.GaussianCorrection
import SedenionicHopf.GaussianFourierTest

/-!
# Uniform approximation by convolution in Lemma 20.10

In real dimension `2*n`, convolution of the corrected test with the
unnormalized Gaussian approximates `λ⁻ⁿ a_R`. The bound below is uniform
in the center, all positive radii, and all `λ ≥ 1`. Its constant is an
explicit Fourier moment of the original test.
-/

namespace SedenionicHopf.GaussianCorrectionConvolution

open MeasureTheory FourierPositive FourierScaling GaussianCorrection
open scoped Real FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n : ℕ} {lam R : ℝ}

theorem gaussian_integrable (hlam : 0 < lam) :
    Integrable (fun y : V => (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) := by
  simp_rw [neg_mul π lam, ← GaussianFourierTest.gaussian_real]
  apply GaussianFourierTest.integrable_gaussian
  rw [Complex.ofReal_re]
  exact mul_pos Real.pi_pos hlam

theorem gaussian_fourier (hdim : Module.finrank ℝ V = 2 * n) (hlam : 0 < lam) (ξ : V) :
    𝓕 (fun y : V => (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) ξ =
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * (Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) := by
  have hb : 0 < ((π * lam : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp_rw [neg_mul π lam, ← GaussianFourierTest.gaussian_real]
  rw [GaussianFourierTest.fourier_gaussian n hdim hb]
  push_cast
  rw [show (π : ℂ) / (π * (lam : ℂ)) = (lam : ℂ)⁻¹ by field_simp, inv_pow,
    show -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (π * (lam : ℂ)) =
      -(π * (‖ξ‖ : ℂ) ^ 2 / (lam : ℂ)) by field_simp; ring]

theorem integrable_convolution (a : SchwartzMap V ℂ) (hlam : 0 < lam) (x : V) :
    Integrable (fun y => a (x - y) * (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) :=
  (gaussian_integrable hlam).bdd_mul
    ((a.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    ⟨_, fun y => a.norm_le_seminorm ℂ (x - y)⟩

/-- Fourier representation of the discrepancy for every `λ > 0`. -/
theorem convolution_sub (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 0 < lam) (k : ℕ) (x : V) :
    (∫ y, corrected a lam k (x - y) * (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) -
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * a x =
    (((lam ^ n)⁻¹ : ℝ) : ℂ) *
      ∫ ξ, phase x ξ * ((Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) *
        𝓕 (corrected a lam k) ξ - 𝓕 a ξ) := by
  let g := fun y : V => (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)
  let b := corrected a lam k
  have hg : Integrable g := gaussian_integrable hlam
  have hi := integrable_phase_mul x (integrable_weighted_transform b hg)
  have ha := (integrable_phase_mul x (fourier_integrable a)).const_mul (((lam ^ n)⁻¹ : ℝ) : ℂ)
  rw [convolution_eq b hg, inversion a x, ← integral_const_mul, ← integral_const_mul]
  simp_rw [mul_assoc (phase _ _) (𝓕 b _)]
  rw [← integral_sub hi ha]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [transform_volume, gaussian_fourier hdim hlam]
  ring

/-- The coefficient that only depends on the original Schwartz test and k. -/
def errorConstant (a : SchwartzMap V ℂ) (k : ℕ) : ℝ :=
  (π ^ (k+1) / (k+1).factorial) * ∫ ξ, ‖ξ‖ ^ (2*k+2) * ‖𝓕 a ξ‖

theorem errorConstant_nonneg (a : SchwartzMap V ℂ) (k : ℕ) : 0 ≤ errorConstant a k :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))

theorem uniform_sharp (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 0 < lam) (hR : 0 < R) (k : ℕ) (x : V) :
    ‖(∫ y, corrected (dilate a R hR) lam k (x - y) * (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) -
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * dilate a R hR x‖ ≤
      (lam ^ (n + (k+1)))⁻¹ * (errorConstant a k * (R ^ (2*k+2))⁻¹) := by
  rw [convolution_sub hdim _ hlam, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (lam ^ n)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  simp_rw [norm_mul (phase _ _), norm_phase, one_mul]
  apply (mul_le_mul_of_nonneg_left (integrated_dilate a hlam hR k) (by positivity)).trans_eq
  rw [errorConstant, pow_add lam n, mul_inv, div_pow]
  ring

/-- The uniform convolution bound in Lemma 20.10. -/
theorem uniform (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 1 ≤ lam) (hR : 0 < R) (k : ℕ) (x : V) :
    ‖(∫ y, corrected (dilate a R hR) lam k (x - y) * (Real.exp (-π * lam * ‖y‖ ^ 2) : ℂ)) -
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * dilate a R hR x‖ ≤
      errorConstant a k * (R ^ (2*k+2))⁻¹ := by
  apply (uniform_sharp hdim a (zero_lt_one.trans_le hlam) hR k x).trans
  exact mul_le_of_le_one_left (mul_nonneg (errorConstant_nonneg a k) (by positivity))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))

/-- Shifted form used when testing the Gaussian correlation identity at
`t = (1 / λ) • J ξ`. No symmetry of the original test is required. -/
theorem uniform_shift (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 1 ≤ lam) (hR : 0 < R) (k : ℕ) (t : V) :
    ‖(∫ h, corrected (dilate a R hR) lam k h * (Real.exp (-π * lam * ‖h + t‖ ^ 2) : ℂ)) -
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * dilate a R hR (-t)‖ ≤
      errorConstant a k * (R ^ (2*k+2))⁻¹ := by
  have he := uniform hdim a hlam hR k (-t)
  rw [← integral_sub_left_eq_self _ volume (-t)] at he
  simp only [sub_sub_cancel] at he
  simpa only [show ∀ h : V, -t - h = -(h + t) from fun h => by abel,
    norm_neg] using he

end
end SedenionicHopf.GaussianCorrectionConvolution
