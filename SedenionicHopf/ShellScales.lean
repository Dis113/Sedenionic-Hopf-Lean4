import SedenionicHopf.WindowDecay
import SedenionicHopf.FourierTestMargin

/-!
# Scales in the frequency cost estimate

A single eventual threshold bounds both exponential errors by Q⁻².
This gives a quadratic scalar error with a coefficient independent
of the lift, the prefactor C, and the polynomial degree p.
-/

namespace SedenionicHopf.ShellScales

open Filter EuclideanWirtinger ExponentialAbsorption BargmannLinearization
  WindowDecay FourierPositive
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {a : SchwartzMap (Source n) ℂ} {B κ μ t Q R : ℝ}

/-- The squared length attached to a Fourier test in real dimension 2n. -/
def squaredLength (a : SchwartzMap (Source n) ℂ) : ℝ :=
  ((a 0).re / (𝓕 a 0).re) ^ (1 / (n : ℝ))

theorem length_pos (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    0 < squaredLength a :=
  Real.rpow_pos_of_pos (div_pos (origin_pos ha h0) h0) _

theorem length_eq [NeZero n] (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    squaredLength a ^ n * (𝓕 a 0).re = (a 0).re := by
  rw [squaredLength, one_div, Real.rpow_inv_natCast_pow
    (div_nonneg (origin_nonneg ha) h0.le) (NeZero.ne n), div_mul_cancel₀ _ h0.ne']

theorem exponent_eq (a : SchwartzMap (Source n) ℂ) :
    FourierTestMargin.exponent a = π * squaredLength a / 2 := by
  rw [FourierTestMargin.exponent, squaredLength]
  ring

theorem dimension_eq (n d : ℕ) [NeZero n] : dimensionScale n d ^ n = (d : ℝ) := by
  rw [dimensionScale, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (NeZero.ne n)]

theorem small_errors (n p : ℕ) (C : ℝ) (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) :
    ∀ᶠ Q : ℝ in atTop, let ε := C * Q ^ p * Real.exp (-B * Q)
      1 ≤ Q ∧ 1 ≤ width κ Q ∧ ε ≤ 1 ∧ ε ≤ (Q ^ 2)⁻¹ ∧
        errorBound n (Q ^ 2) (width κ Q) ε ≤ (Q ^ 2)⁻¹ := by
  filter_upwards [negligible n p 2 C hB hκ hr, eventually_pow_mul_exp_le C (p+2) hB]
    with Q h he
  obtain ⟨hQ,hS,hε,hb⟩ := h
  have hq := zero_lt_one.trans_le hQ
  intro ε
  refine ⟨hQ,hS,hε,?_,?_⟩
  · rw [← one_div, le_div_iff₀ (by positivity)]
    rw [pow_add, neg_zero, zero_mul, Real.exp_zero] at he
    unfold ε
    convert he using 1
    ring
  · rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (hb.trans (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB.le) hq.le)))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_mul_of_one_le_right (errorBound_nonneg _ _ _ _) (one_le_pow₀ (by nlinarith))

theorem radius_le (hQ : 1 ≤ Q) (ht : 0 ≤ t) (hr : R ^ 2 = μ * Q + t) :
    R ^ 2 ≤ (μ + t) * Q := by nlinarith

/-- Choose the comparison parameter η = Q⁻² in the scalar estimate. -/
theorem scalar_loss {H ε S : ℝ} (hQ : 1 ≤ Q) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hr : R ^ 2 = μ * Q + t) (hs : S ^ 2 = κ ^ 2 * Q ^ 3)
    (hH : 0 ≤ H) (hε : 0 ≤ ε) (hH' : H ≤ (Q ^ 2)⁻¹) (hε' : ε ≤ (Q ^ 2)⁻¹) :
    (Q ^ 2)⁻¹ + R ^ 2 / S ^ 2 + (H + ε) ^ 2 / (Q ^ 2)⁻¹ ≤
      (5 + (μ + t) / κ ^ 2) / Q ^ 2 := by
  have hp := zero_lt_one.trans_le hQ
  rw [hs]
  calc
    _ ≤ (Q ^ 2)⁻¹ + (μ + t) * Q / (κ ^ 2 * Q ^ 3) +
        ((Q ^ 2)⁻¹ + (Q ^ 2)⁻¹) ^ 2 / (Q ^ 2)⁻¹ := by
      have := radius_le hQ ht hr
      gcongr
    _ = _ := by field_simp; ring

end
end SedenionicHopf.ShellScales
