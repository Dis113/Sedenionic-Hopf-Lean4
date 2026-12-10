import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numerical margin in Theorem 20.5

The increment by one in the squared radius gives a gain of at least
`a / (B * Q)` in the scalar lower bound. After multiplication by Q,
both the first-moment error and the integrated overlap error tend to
zero. Thus a single threshold works for all larger real scales.
-/

namespace SedenionicHopf.FourierMargin

open Filter
open scoped Topology

noncomputable section

/-- Interaction radius for a test with exponent B at scale Q. -/
def radius (B Q : ℝ) : ℝ := Real.sqrt (2 * (B * Q + 1) / Real.pi)

theorem radius_pos {B Q : ℝ} (hB : 0 < B) (hQ : 0 < Q) : 0 < radius B Q := by
  unfold radius
  positivity

theorem radius_sq {B Q : ℝ} (hB : 0 < B) (hQ : 0 < Q) :
    radius B Q ^ 2 = 2 * (B * Q + 1) / Real.pi :=
  Real.sq_sqrt (by positivity)

private theorem ratio_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun Q : ℝ => radius B Q ^ 2 / Q) atTop (𝓝 (2 * B / Real.pi)) := by
  have ht : Tendsto (fun Q : ℝ => 2 * (B + Q⁻¹) / Real.pi) atTop
      (𝓝 (2 * B / Real.pi)) := by
    simpa only [add_zero] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add B).const_mul 2).div_const Real.pi
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
  rw [radius_sq hB hQ]
  field_simp
  ring

private theorem radius_div_limit {B : ℝ} (hB : 0 < B) :
    Tendsto (fun Q : ℝ => radius B Q / Q) atTop (𝓝 0) := by
  have ht : Tendsto (fun Q : ℝ => Real.sqrt (radius B Q ^ 2 / Q * Q⁻¹)) atTop (𝓝 0) := by
    simpa using ((ratio_limit hB).mul tendsto_inv_atTop_zero).sqrt
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
  rw [show radius B Q ^ 2 / Q * Q⁻¹ = (radius B Q / Q) ^ 2 by
    rw [div_pow, pow_two Q, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]]
  exact Real.sqrt_sq (div_nonneg (radius_pos hB hQ).le hQ.le)

private theorem gain (n : ℕ) (hn : 0 < n) {a b B Q : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hQ : 0 < Q) (hrel : (2 * B / Real.pi) ^ n * b = a) :
    a + a / B / Q ≤ (radius B Q ^ 2 / Q) ^ n * b := by
  have hf : radius B Q ^ 2 / Q = (2 * B / Real.pi) * (1 + 1 / (B * Q)) := by
    rw [radius_sq hB hQ]
    field_simp
    ring
  have hpow := le_self_pow₀ (show (1 : ℝ) ≤ 1 + 1 / (B * Q) by
    exact le_add_of_nonneg_right (by positivity)) hn.ne'
  rw [hf, mul_pow]
  calc
    a + a / B / Q = (2 * B / Real.pi) ^ n * (1 + 1 / (B * Q)) * b := by
      rw [← hrel]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hb.le

private theorem scaled_errors (n : ℕ) {a B J V : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∀ᶠ Q : ℝ in atTop, let R := radius B Q
      (R ^ 2 / Q) ^ n *
        (a * |V| * (Q⁻¹) ^ 2 + 4 * ((2 * n : ℕ) : ℝ) * |J| * (R / Q)) < a / B := by
  have hzero : Tendsto (fun Q : ℝ =>
      (radius B Q ^ 2 / Q) ^ n *
        (a * |V| * (Q⁻¹) ^ 2 + 4 * ((2 * n : ℕ) : ℝ) * |J| * (radius B Q / Q)))
      atTop (𝓝 0) := by
    simpa using ((ratio_limit hB).pow n).mul
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (a * |V|) |>.add
        ((radius_div_limit hB).const_mul (4 * ((2 * n : ℕ) : ℝ) * |J|)))
  exact hzero.eventually (gt_mem_nhds (div_pos ha hB))

/-- At all sufficiently large scales the Fourier lower bound strictly exceeds
the upper bound permitted by overlap error `Q^(-n-3)`. -/
theorem eventually_margin (n : ℕ) (hn : 0 < n) {a b B J V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hrel : (2 * B / Real.pi) ^ n * b = a) :
    ∀ᶠ Q : ℝ in Filter.atTop, let R := radius B Q
      a * (1 + (Q ^ (n + 3))⁻¹ * (R ^ (2 * n) * V)) <
        (R ^ (2 * n) / Q ^ n) * (b - (((2 * n : ℕ) : ℝ) * R / (Q ^ 2 / 4)) * J) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), scaled_errors (J := J) (V := V) n ha hB]
    with Q hQ he
  let R := radius B Q
  let D := (R ^ 2 / Q) ^ n
  have hD : R ^ (2 * n) / Q ^ n = D := by rw [pow_mul, ← div_pow]
  have hcost : a * ((Q ^ (n + 3))⁻¹ * (R ^ (2 * n) * V)) +
      D * ((((2 * n : ℕ) : ℝ) * R / (Q ^ 2 / 4)) * J) < a / B / Q := by
    rw [lt_div_iff₀ hQ]
    dsimp only at he
    rw [abs_of_nonneg hV, abs_of_nonneg hJ] at he
    refine lt_of_eq_of_lt ?_ he
    change _ = D * (a * V * (Q⁻¹) ^ 2 + 4 * ((2 * n : ℕ) : ℝ) * J * (R / Q))
    rw [← hD, pow_add]
    field_simp
    ring
  have hg : a + a / B / Q ≤ D * b := gain n hn hb hB hQ hrel
  change a * (1 + (Q ^ (n + 3))⁻¹ * (R ^ (2 * n) * V)) <
    (R ^ (2 * n) / Q ^ n) * (b - (((2 * n : ℕ) : ℝ) * R / (Q ^ 2 / 4)) * J)
  rw [hD, mul_sub, mul_add, mul_one]
  exact lt_sub_iff_add_lt.mpr (by rw [add_assoc]; exact (add_lt_add_left hcost a).trans_le hg)

end
end SedenionicHopf.FourierMargin
