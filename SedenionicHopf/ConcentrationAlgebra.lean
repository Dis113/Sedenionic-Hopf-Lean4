import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Normalization of the two spectral estimates

Divide the shell bound by its leading coefficient. The mass upper
bound then controls both sides of the mass error and the weighted loss.
-/

namespace SedenionicHopf.ConcentrationAlgebra

open scoped Real

noncomputable section

variable {μ Q R K B x a c L C D m v δ : ℝ}

/-- Compare the two radii only after using positivity of the main factor. -/
theorem normalize (hμ : 0 < μ) (hQ : 0 < Q) (hK : 0 < K)
    (hR : R ^ 2 = μ * Q + 1 / π) (hB : B = π * μ / 2) (hx : 0 ≤ x)
    (h : x / R ^ 2 ≤ Real.exp (π * μ * Q) / R ^ 6 *
      ((π * μ * Real.sqrt K * Q * Real.exp (-B * Q)) ^ 2 / π ^ 2) * v) :
    x ≤ K * v := by
  have hr : 0 < R ^ 2 := hR.symm ▸ (by positivity : 0 < μ * Q + 1 / π)
  have hR0 : R ≠ 0 := by exact fun he => by rw [he] at hr; norm_num at hr
  have he : Real.exp (π * μ * Q) * Real.exp (-B * Q) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, hB, show π * μ * Q +
      (-(π * μ / 2) * Q + -(π * μ / 2) * Q) = 0 by ring, Real.exp_zero]
  have hh : x * (R ^ 2) ^ 2 ≤ (μ * Q) ^ 2 * (K * v) := by
    have ha := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R ^ 6)
    have hi : R ^ 6 * (Real.exp (π * μ * Q) / R ^ 6 *
        ((π * μ * Real.sqrt K * Q * Real.exp (-B * Q)) ^ 2 / π ^ 2) * v) =
        (Real.exp (π * μ * Q) * Real.exp (-B * Q) ^ 2) *
          ((μ * Q) ^ 2 * ((Real.sqrt K) ^ 2 * v)) := by
      generalize Real.sqrt K = u
      field_simp; ring
    rwa [hi, he, one_mul, Real.sq_sqrt hK.le, show R ^ 6 * (x / R ^ 2) =
      x * (R ^ 2) ^ 2 by field_simp; ring] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (μ * Q) ^ 2)
  rw [mul_comm _ x]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (hR.symm ▸ le_add_of_nonneg_right (by positivity) : μ * Q ≤ R ^ 2) 2) hx).trans hh

/-- Uniform quantitative bound for the mass and truncated second moment. -/
theorem combine (ha : 0 < a) (hc : 0 < c) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hQ : 1 ≤ Q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hv : 0 ≤ v)
    (hu : m ≤ 1 + D * (δ + Q⁻¹))
    (hl : a - L / Q ≤ (a + C / Q) * m - c * v) :
    |m - 1| + v ≤ (D + (L + C * (1 + 2 * D)) / a +
      (L + C * (1 + 2 * D) + a * D) / c) * (δ + Q⁻¹) := by
  let W := L + C * (1 + 2 * D)
  let e := δ + Q⁻¹
  have hq := zero_lt_one.trans_le hQ
  have he : 0 ≤ e := by unfold e; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hm : m ≤ 1 + 2 * D := by
    linarith only [hu,mul_le_mul_of_nonneg_left
      (show δ + Q⁻¹ ≤ 2 by linarith [inv_le_one_of_one_le₀ hQ]) hD]
  have hx : c * v ≤ a * (m - 1) + W * e := by
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ C / Q by positivity)
    have h' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ : Q⁻¹ ≤ e) hw
    unfold W at *
    simp only [div_eq_mul_inv] at *
    unfold e
    linarith only [h,h',hl]
  have h1 : |m - 1| ≤ (D + W / a) * e := by
    rw [add_mul]
    apply abs_le.mpr
    constructor
    · have hlow : -(W / a * e) ≤ m - 1 := by
        rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ ha]
        linarith [mul_nonneg hc.le hv]
      exact (neg_le_neg (le_add_of_nonneg_left (mul_nonneg hD he))).trans hlow
    · exact (sub_le_iff_le_add'.mpr hu).trans (le_add_of_nonneg_right (by positivity))
  have h2 : v ≤ (W + a * D) / c * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hh : m - 1 ≤ D * e := sub_le_iff_le_add'.mpr hu
    linarith only [hx,mul_le_mul_of_nonneg_left hh ha.le]
  rw [add_mul]
  exact add_le_add h1 h2

end
end SedenionicHopf.ConcentrationAlgebra
