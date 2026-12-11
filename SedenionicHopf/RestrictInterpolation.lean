import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt

/-!
# Interpolating the local restriction estimate

An upper cap and a quadratic estimate with a nonnegative remainder give
a linear estimate with the same remainder. The cap need not be integrable.
-/

namespace SedenionicHopf.RestrictInterpolation

open MeasureTheory

private theorem pointwise {f g h A P : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hcap : f ≤ P) (hres : f ≤ A * g ^ 2 + 32 * h) :
    f ≤ Real.sqrt (A * P) * g + 32 * h := by
  rw [← sub_le_iff_le_add] at hres ⊢
  have htop : f - 32 * h ≤ P := (sub_le_self f (by positivity)).trans hcap
  have hpos : 0 ≤ Real.sqrt (A * P) * g := by positivity
  by_cases hsmall : f - 32 * h ≤ 0
  · exact hsmall.trans hpos
  apply le_of_sq_le_sq _ hpos
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hP), mul_right_comm A P, sq (f - 32 * h)]
  exact mul_le_mul hres htop (le_of_not_ge hsmall) (by positivity)

/-- Integrating the cap-interpolated restriction estimate costs only the
first moment of `g` and the original exterior error. -/
theorem integrate {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
    {A P : ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hgn : ∀ y, 0 ≤ g y) (hhn : ∀ y, 0 ≤ h y) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hcap : ∀ y, f y ≤ P) (hres : ∀ y, f y ≤ A * (g y)^2 + 32 * h y) :
    (∫ y, f y ∂μ) ≤ Real.sqrt (A*P) * (∫ y, g y ∂μ) + 32 * (∫ y, h y ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul (Real.sqrt (A * P))) (hh.const_mul 32)]
  exact integral_mono hf ((hg.const_mul _).add (hh.const_mul _))
    (fun y => pointwise (hgn y) (hhn y) hA hP (hcap y) (hres y))

end SedenionicHopf.RestrictInterpolation
