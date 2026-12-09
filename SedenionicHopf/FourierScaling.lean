import SedenionicHopf.FourierPositive
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dilation of an actual Fourier-positive Schwartz test

The transfer argument in Theorem 20.5 uses `a (x / R)`.  This module
constructs that function in Schwartz space and proves its Fourier scaling
formula from the change of variables for Euclidean Haar measure.  Fourier
positivity and the sign condition outside radius `R` are consequences of
the corresponding properties of the original test.
-/

namespace SedenionicHopf.FourierScaling

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Positive spatial dilation of a Schwartz function. -/
def dilate (a : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ V R⁻¹ (inv_ne_zero hR.ne')).toContinuousLinearEquiv a

@[simp] theorem dilate_apply (a : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R)
    (x : V) : dilate a R hR x = a (R⁻¹ • x) := rfl

@[simp] theorem dilate_zero (a : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R) :
    dilate a R hR 0 = a 0 := by simp

section Fourier

variable [MeasurableSpace V] [BorelSpace V]

/-- The literal Fourier integral scales with the Euclidean Jacobian. -/
theorem fourier_dilate (a : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R) (ξ : V) :
    𝓕 (dilate a R hR) ξ = R ^ Module.finrank ℝ V • 𝓕 a (R • ξ) := by
  have hinner (x : V) : ⟪R⁻¹ • x, R • ξ⟫ = ⟪x, ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hR.ne', one_mul]
  simp only [Real.fourierIntegral_eq, dilate_apply]
  calc
    (∫ x, Real.fourierChar (-⟪x, ξ⟫) • a (R⁻¹ • x)) =
        ∫ x, Real.fourierChar (-⟪R⁻¹ • x, R • ξ⟫) • a (R⁻¹ • x) := by
          simp only [hinner]
    _ = R ^ Module.finrank ℝ V •
        ∫ x, Real.fourierChar (-⟪x, R • ξ⟫) • a x :=
      Measure.integral_comp_inv_smul_of_nonneg volume
        (fun x => Real.fourierChar (-⟪x, R • ξ⟫) • a x) hR.le

@[simp] theorem fourier_dilate_zero (a : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R) :
    𝓕 (dilate a R hR) 0 = R ^ Module.finrank ℝ V • 𝓕 a 0 := by
  simpa only [smul_zero] using fourier_dilate a R hR 0

/-- Dilation preserves nonnegativity of the actual Fourier transform. -/
theorem dilate_hasNonnegativeFourier {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (R : ℝ) (hR : 0 < R) :
    FourierPositive.HasNonnegativeFourier (dilate a R hR) := by
  intro ξ
  rw [fourier_dilate]
  constructor
  · simp only [Complex.smul_im, (ha (R • ξ)).1, smul_zero]
  · simp only [Complex.smul_re, smul_eq_mul]
    exact mul_nonneg (pow_nonneg hR.le _) (ha (R • ξ)).2

/-- Strict Fourier positivity at zero is preserved as well. -/
theorem fourier_dilate_zero_pos {a : SchwartzMap V ℂ}
    (ha : 0 < (𝓕 a 0).re) (R : ℝ) (hR : 0 < R) :
    0 < (𝓕 (dilate a R hR) 0).re := by
  rw [fourier_dilate_zero, Complex.smul_re, smul_eq_mul]
  exact mul_pos (pow_pos hR _) ha

end Fourier

theorem dilate_real {a : SchwartzMap V ℂ} (ha : ∀ x, (a x).im = 0)
    (R : ℝ) (hR : 0 < R) (x : V) : (dilate a R hR x).im = 0 :=
  ha (R⁻¹ • x)

theorem dilate_even {a : SchwartzMap V ℂ} (ha : Function.Even a)
    (R : ℝ) (hR : 0 < R) : Function.Even (dilate a R hR) := by
  intro x
  simp only [dilate_apply, smul_neg]
  exact ha (R⁻¹ • x)

/-- The unit-radius sign condition becomes the radius-`R` condition. -/
theorem dilate_nonpos_outside {a : SchwartzMap V ℂ}
    (ha : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (R : ℝ) (hR : 0 < R)
    (x : V) (hx : R ≤ ‖x‖) : (dilate a R hR x).re ≤ 0 := by
  rw [dilate_apply]
  apply ha
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    1 = R⁻¹ * R := (inv_mul_cancel₀ hR.ne').symm
    _ ≤ R⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)

end

end SedenionicHopf.FourierScaling
