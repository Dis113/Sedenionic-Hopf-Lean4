import SedenionicHopf.GaussianCorrection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One-sided control of the corrected multiplier

The scalar lower bound in Lemma 20.10 only needs the zeroth summand of
the truncated exponential. The real part of the original transform has
a global quadratic lower bound from a physical-space second moment.
-/

namespace SedenionicHopf.ShellScalarMultiplier

open MeasureTheory FourierPositive FourierScaling GaussianCorrection
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem cos_loss (x ξ : V) :
    1 - Real.cos (2 * π * -⟪x, ξ⟫) ≤ 2 * π ^ 2 * ‖ξ‖ ^ 2 * ‖x‖ ^ 2 := by
  have hi : ⟪x, ξ⟫ ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa using norm_inner_le_norm (𝕜 := ℝ) x ξ) _
  calc
    _ ≤ (2 * π * -⟪x, ξ⟫) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * -⟪x, ξ⟫)]
    _ = 2 * π ^ 2 * ⟪x, ξ⟫ ^ 2 := by ring
    _ ≤ 2 * π ^ 2 * (‖x‖ * ‖ξ‖) ^ 2 := by gcongr
    _ = _ := by ring

private theorem phase_loss (x ξ : V) (z : ℂ) (hz : z.im = 0) :
    z.re - (Real.fourierChar (-⟪x, ξ⟫) • z).re ≤
      2 * π ^ 2 * ‖ξ‖ ^ 2 * (‖x‖ ^ 2 * ‖z‖) := by
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    Complex.mul_re, hz, mul_zero, sub_zero, Complex.exp_re,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
    zero_mul, zero_sub, neg_zero, Real.exp_zero, one_mul]
  calc
    _ = (1 - Real.cos (2 * π * -⟪x, ξ⟫)) * z.re := by ring
    _ ≤ (1 - Real.cos (2 * π * -⟪x, ξ⟫)) * ‖z‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (sub_nonneg.mpr (Real.cos_le_one _))
    _ ≤ _ := (mul_le_mul_of_nonneg_right (cos_loss x ξ) (norm_nonneg z)).trans_eq (by ring)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A uniform upper bound for the unscaled Fourier multiplier. -/
def mass (a : SchwartzMap V ℂ) : ℝ := ∫ x, ‖a x‖

/-- The constant for the quadratic estimate at the origin. -/
def second (a : SchwartzMap V ℂ) : ℝ := 2 * π ^ 2 * ∫ x, ‖x‖ ^ 2 * ‖a x‖

theorem mass_nonneg (a : SchwartzMap V ℂ) : 0 ≤ mass a :=
  integral_nonneg fun _ => norm_nonneg _

theorem second_nonneg (a : SchwartzMap V ℂ) : 0 ≤ second a :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem upper (a : SchwartzMap V ℂ) (ξ : V) : (𝓕 a ξ).re ≤ mass a :=
  (Complex.re_le_norm _).trans (norm_transform_le volume a ξ)

theorem quadratic {a : SchwartzMap V ℂ} (har : ∀ x, (a x).im = 0) (ξ : V) :
    (𝓕 a 0).re - second a * ‖ξ‖ ^ 2 ≤ (𝓕 a ξ).re := by
  have hi : Integrable (fun x => Real.fourierChar (-⟪x, ξ⟫) • a x) :=
    (Real.fourierIntegral_convergent_iff ξ).2 a.integrable
  have h0 : 𝓕 a 0 = ∫ x, a x := by simp [Real.fourierIntegral_eq]
  rw [sub_le_comm, h0, Real.fourierIntegral_eq]
  have hi' : Integrable (fun x => a x) := a.integrable
  have hsub := integral_sub hi'.re hi.re
  rw [integral_re hi', integral_re hi] at hsub
  refine le_trans (le_of_eq hsub.symm) ?_
  refine (integral_mono (hi'.re.sub hi.re)
    ((SchwartzMap.integrable_pow_mul volume a 2).const_mul (2 * π ^ 2 * ‖ξ‖ ^ 2))
      (fun x => phase_loss x ξ (a x) (har x))).trans_eq ?_
  rw [integral_const_mul, second]
  ring

theorem one_le_truncated (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ truncated k u := by
  have h := Finset.single_le_sum (f := fun j : ℕ => u ^ j / j.factorial)
    (s := Finset.range (k + 1)) (fun _ _ => by positivity)
      (show 0 ∈ Finset.range (k + 1) by simp)
  simpa [truncated] using h

/-- The correction is monotone for every truncation order. -/
theorem corrected_lower {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) (k : ℕ) (ξ : V) :
    R ^ Module.finrank ℝ V * (𝓕 a (R • ξ)).re ≤
      (𝓕 (corrected (dilate a R hR) lam k) ξ).re := by
  rw [fourier_corrected, fourier_dilate, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero, Complex.smul_re, smul_eq_mul]
  exact le_mul_of_one_le_right (mul_nonneg (by positivity) (ha _).2)
    (one_le_truncated _ (by positivity))

end
end SedenionicHopf.ShellScalarMultiplier
