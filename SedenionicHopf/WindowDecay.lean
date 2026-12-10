import SedenionicHopf.BargmannLinearization

/-!
# Window scales and negligibility to every polynomial order

On the scale T = Q² and S = κ Q^(3/2) the widened Gaussian costs
exp(-π Q / (32 κ²)). The proof needs only B < π / (32 κ²).
All thresholds are independent of the dimension of the target.
-/

namespace SedenionicHopf.WindowDecay

open Filter BargmannLinearization ExponentialAbsorption
open scoped Real Topology

noncomputable section

variable {κ Q B : ℝ}

def width (κ Q : ℝ) := κ * Q ^ (3 / 2 : ℝ)

theorem width_sq (κ : ℝ) (hQ : 0 ≤ Q) : width κ Q ^ 2 = κ ^ 2 * Q ^ 3 := by
  rw [width, mul_pow, ← Real.rpow_mul_natCast hQ]
  rw [show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]

theorem rate_of_window (hκ : 0 < κ) (hr : 2 * B + 1 < π / (16 * κ ^ 2)) :
    B < π / (32 * κ ^ 2) := by
  have ha : π / (16 * κ ^ 2) = 2 * (π / (32 * κ ^ 2)) := by field_simp; ring
  linarith

theorem width_large (hκ : 0 < κ) : ∀ᶠ Q : ℝ in atTop, 1 ≤ width κ Q :=
  ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ).eventually
    (eventually_ge_atTop 1)

private theorem inner_exp (γ : ℝ) : ∀ᶠ Q : ℝ in atTop,
    Real.exp (-π * (Q ^ 2) ^ 2 / 16) ≤ Real.exp (-γ * Q) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (16 * γ / π)] with Q hQ h
  have hp := zero_lt_one.trans_le hQ
  have h1 : 16 * γ ≤ Q ^ 3 * π :=
    ((div_le_iff₀ Real.pi_pos).mp h).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hQ (by decide)) Real.pi_pos.le)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right h1 hp.le]

private theorem outer_exp (hκ : 0 < κ) (hQ : 0 < Q) {γ : ℝ} (hr : γ ≤ π / (32 * κ ^ 2)) :
    Real.exp (-π * (Q ^ 2) ^ 2 / (32 * width κ Q ^ 2)) ≤ Real.exp (-γ * Q) := by
  rw [width_sq _ hQ.le, Real.exp_le_exp]
  calc
    _ = -(π / (32 * κ ^ 2)) * Q := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hr) hQ.le

private theorem middle_exp (hQ : 0 < Q) {γ : ℝ} (hr : γ ≤ 2 * B) (C : ℝ) (p : ℕ) :
    (C * Q ^ p * Real.exp (-B * Q)) ^ 2 ≤ C ^ 2 * Q ^ (2 * p) * Real.exp (-γ * Q) := by
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.mul_comm 2 p, pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hr hQ.le]

private theorem envelope (n p : ℕ) (C : ℝ) (hκ : 0 < κ) {γ : ℝ}
    (hb : γ ≤ 2 * B) (hr : γ ≤ π / (32 * κ ^ 2)) :
    ∀ᶠ Q : ℝ in atTop, errorBound n (Q ^ 2) (width κ Q) (C * Q ^ p * Real.exp (-B * Q)) ≤
      (decayCoeff n + C ^ 2 + coarse n) * Q ^ (2 * p) * Real.exp (-γ * Q) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), inner_exp γ] with Q hQ h
  have hp := zero_lt_one.trans_le hQ
  have hs {A x : ℝ} (ha : 0 ≤ A) (hx : x ≤ Real.exp (-γ * Q)) :
      A * x ≤ A * Q ^ (2 * p) * Real.exp (-γ * Q) :=
    (mul_le_mul_of_nonneg_left hx ha).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ha (one_le_pow₀ hQ)) (Real.exp_pos _).le)
  unfold errorBound
  simp only [add_mul]
  exact add_le_add (add_le_add (hs (by unfold decayCoeff; positivity) h)
    (middle_exp hp hb C p)) (hs (by unfold coarse; positivity) (outer_exp hκ hp hr))

/-- Each prescribed polynomial loss is absorbed at the original rate B.
The same bound controls both L¹ and L² when S ≥ 1. -/
theorem negligible (n p j : ℕ) (C : ℝ) (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) :
    ∀ᶠ Q : ℝ in atTop, 1 ≤ Q ∧ 1 ≤ width κ Q ∧ C * Q ^ p * Real.exp (-B * Q) ≤ 1 ∧
      Q ^ j * (errorBound n (Q ^ 2) (width κ Q) (C * Q ^ p * Real.exp (-B * Q)) *
        (2 * width κ Q ^ 2) ^ n) ≤ Real.exp (-B * Q) := by
  let γ := min (2 * B) (π / (32 * κ ^ 2))
  have hγ : B < γ := lt_min (by linarith) hr
  filter_upwards [eventually_ge_atTop (1 : ℝ), width_large hκ,
    eventually_pow_mul_exp_le C p hB,
    envelope n p C hκ (min_le_left _ _) (min_le_right _ _),
    eventually_pow_mul_exp_le ((decayCoeff n + C ^ 2 + coarse n) * (2 * κ ^ 2) ^ n)
      (2 * p + 3 * n + j) hγ] with Q hQ hS hε he h
  have hp := zero_lt_one.trans_le hQ
  refine ⟨hQ,hS,by simpa using hε,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (2 * width κ Q ^ 2) ^ n)) (by positivity : 0 ≤ Q ^ j)) ?_
  apply le_trans (le_of_eq _) h
  rw [width_sq _ hp.le, pow_add, pow_add, pow_mul Q 3 n, ← mul_assoc 2 (κ ^ 2), mul_pow]
  ring

end
end SedenionicHopf.WindowDecay
