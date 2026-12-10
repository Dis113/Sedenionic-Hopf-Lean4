import SedenionicHopf.WindowDecay

/-!
# Exponential budget on the lower half of the frequency ball

At the manuscript rate B = π μ / 2 the low-frequency weight grows
strictly more slowly than the squared error decays. The estimate
retains the size of the tilted Gaussian correction, namely S⁻².
-/

namespace SedenionicHopf.GaussianLowDecay

open Filter WindowDecay BargmannLinearization ExponentialAbsorption
open scoped Real

noncomputable section

variable {S Q κ μ t R B C : ℝ}

private theorem factor (n : ℕ) (hS : 0 < S) (x : ℝ) :
    ((S ^ 2 / 2) ^ n)⁻¹ * (x * S ^ n) ^ 2 = 2 ^ n * x ^ 2 := by
  rw [div_pow, mul_pow, ← pow_mul S n 2, Nat.mul_comm n 2, pow_mul S 2 n]
  field_simp
  ring

private theorem exponent (hμ : 0 < μ) (hκ : 0 < κ) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ R : ℝ, R ^ 2 = μ * Q + t →
      π * (1 + (width κ Q ^ 2)⁻¹) * R ^ 2 / 2 ≤ 3 / 2 * (π * μ / 2) * Q := by
  filter_upwards [eventually_ge_atTop (5 * t / μ), eventually_ge_atTop (0 : ℝ),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)] with Q h hQ hS
  change 2 ≤ width κ Q at hS
  intro R hR
  have hs : 4 ≤ width κ Q ^ 2 := by nlinarith
  have hl : 1 + (width κ Q ^ 2)⁻¹ ≤ 5 / 4 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hs
    rw [one_div, one_div] at this
    linarith
  have hu : R ^ 2 ≤ 6 / 5 * μ * Q := by linarith [(div_le_iff₀ hμ).mp h]
  calc
    _ ≤ π * (5 / 4) * (6 / 5 * μ * Q) / 2 := by gcongr
    _ = _ := by ring

private theorem saving (n p : ℕ) (hQ : 1 ≤ Q) (hS : 1 ≤ S)
    (hscale : S ^ 2 = κ ^ 2 * Q ^ 3) (u : ℝ) (hu : u ≤ 3 / 2 * B * Q)
    {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ (1+C) * Q ^ p * Real.exp (-B * Q))
    (he : 2 * (κ ^ 2) ^ 2 * 2 ^ n * (1+C) ^ 2 * Q ^ (6 + 2*p) *
      Real.exp (-(B/2) * Q) ≤ 1) :
    (1 + S ^ 2) * Real.exp u * ((S ^ 2 / 2) ^ n)⁻¹ * (x * S ^ n) ^ 2 ≤ 1 / S ^ 2 := by
  have hs := zero_lt_one.trans_le hS
  have hp := zero_lt_one.trans_le hQ
  rw [mul_assoc _ (((S ^ 2 / 2) ^ n)⁻¹), factor n hs, le_div_iff₀ (by positivity : 0 < S ^ 2)]
  calc
    _ ≤ (2 * S ^ 2) * Real.exp (3/2 * B * Q) * (2 ^ n *
        ((1+C) * Q ^ p * Real.exp (-B * Q)) ^ 2) * S ^ 2 := by
      have : 1 + S ^ 2 ≤ 2 * S ^ 2 := by nlinarith
      gcongr
    _ = 2 * (S ^ 2) ^ 2 * 2 ^ n * (1+C) ^ 2 * Q ^ (2*p) *
        (Real.exp (3/2 * B * Q) * Real.exp (-B * Q) ^ 2) := by
      rw [Nat.mul_comm 2 p, pow_mul]; ring
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, hscale, pow_add]
      push_cast
      rw [show 3 / 2 * B * Q + 2 * (-B * Q) = -(B / 2) * Q by ring]
      ring
    _ ≤ _ := he

/-- Absorb the squared Fourier error and the low-frequency multiplier.
The threshold is uniform in the representative and its target dimension. -/
theorem budget (n p : ℕ) (hC : 0 ≤ C) (hμ : 0 < μ) (hκ : 0 < κ)
    (hr : π * μ / 2 < π / (32 * κ ^ 2)) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ R : ℝ, R ^ 2 = μ * Q + t →
      let S := width κ Q
      let ε := C * Q ^ p * Real.exp (-(π * μ / 2) * Q)
      (1 + S ^ 2) * Real.exp (π * (1 + (S ^ 2)⁻¹) * R ^ 2 / 2) *
        ((S ^ 2 / 2) ^ n)⁻¹ * ((errorBound n (Q ^ 2) S ε + ε) * S ^ n) ^ 2 ≤ 1 / S ^ 2 := by
  let B := π * μ / 2
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [negligible n p 0 C hB hκ hr, exponent hμ hκ t,
    eventually_pow_mul_exp_le (2 * (κ ^ 2) ^ 2 * 2 ^ n * (1+C) ^ 2) (6 + 2*p)
      (by positivity : 0 < B / 2)] with Q h he hf
  obtain ⟨hQ,hS,_,herr⟩ := h
  have hp := zero_lt_one.trans_le hQ
  intro R hR S ε
  have hn : 0 ≤ errorBound n (Q ^ 2) S ε := errorBound_nonneg _ _ _ _
  have hε : 0 ≤ ε := by unfold ε; positivity
  refine saving n p hQ hS (width_sq κ hp.le) _ (he R hR) (add_nonneg hn hε) ?_
    (by simpa using hf)
  have h1 : 1 ≤ 2 * S ^ 2 := by change 1 ≤ S at hS; nlinarith
  rw [pow_zero, one_mul] at herr
  have hh : errorBound n (Q ^ 2) S ε ≤ Real.exp (-B * Q) :=
    (le_mul_of_one_le_right hn (one_le_pow₀ h1 (n := n))).trans herr
  rw [add_mul, add_mul, one_mul]
  exact add_le_add ((hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_pow₀ hQ (n := p))))) le_rfl

end
end SedenionicHopf.GaussianLowDecay
