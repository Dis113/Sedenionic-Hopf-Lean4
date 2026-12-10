import SedenionicHopf.ShellScales

/-!
# The first-order gain from increasing the squared test radius

Bernoulli's inequality gives the leading term with no loss. The
remaining budget consists of the scalar comparison, the convolution
error, and the surplus of low-frequency mass. The final constants
are independent of the degree and prefactor of the lift error.
-/

namespace SedenionicHopf.ShellExpansion

open ShellScales

noncomputable section

variable {n : ℕ} {d Q μ R t κ A H K L : ℝ}

/-- Lower and upper estimates for R^(2n)/d on the actual scale. -/
theorem radius_bounds (hQ : 1 ≤ Q) (hd : Q ^ n = d) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hR : R ^ 2 = μ * Q + t) (hH : 0 ≤ H) (hA : μ ^ n * H = A) :
    A + n * A * t / (μ * Q) ≤ d⁻¹ * R ^ (2 * n) * H ∧
    d⁻¹ * R ^ (2 * n) ≤ (μ + t) ^ n := by
  have hq := zero_lt_one.trans_le hQ
  have he : d⁻¹ * R ^ (2 * n) = (R ^ 2 / Q) ^ n := by
    rw [pow_mul, div_pow, hd, div_eq_inv_mul]
  rw [he]
  constructor
  · have hu : R ^ 2 / Q = (1 + t / (μ * Q)) * μ := by
      rw [hR]
      field_simp
      ring
    rw [hu, mul_pow, mul_assoc _ (μ ^ n) H, hA]
    have ha : 0 ≤ A := hA ▸ mul_nonneg (pow_nonneg hμ.le n) hH
    have hp : 0 ≤ t / (μ * Q) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (show -2 ≤ t / (μ * Q) by linarith) n) ha)
    exact le_of_eq (by ring)
  · exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hq).mpr (radius_le hQ ht hR)) n

/-- Coefficient of Q⁻² in the one-sided estimate for the normalized shell. -/
def loss (n : ℕ) (A K L μ t κ : ℝ) : ℝ :=
  (μ + t) ^ n * K * (5 + (μ + t) / κ ^ 2) + L + A * (2 ^ n + 1) / κ ^ 2

theorem loss_nonneg (n : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hμ : 0 < μ) (ht : 0 ≤ t) (κ : ℝ) : 0 ≤ loss n A K L μ t κ := by
  unfold loss
  positivity

private theorem surplus (n : ℕ) (ha : 0 ≤ A) (hQ : 1 ≤ Q) (hκ : 0 < κ) :
    A * (1 + (2 ^ n + 1) / (κ ^ 2 * Q ^ 3)) ≤
      A + (A * (2 ^ n + 1) / κ ^ 2) / Q ^ 2 := by
  have hq := zero_lt_one.trans_le hQ
  rw [mul_add, mul_one, mul_div_assoc', div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide : 2 ≤ 3)) (sq_nonneg _)))

/-- Combine the two estimates for the same tested mass. -/
theorem compare {e I M Z : ℝ} (hQ : 1 ≤ Q) (hd : Q ^ n = d)
    (hμ : 0 < μ) (ht : 0 ≤ t) (hκ : 0 < κ) (hR : R ^ 2 = μ * Q + t)
    (hH : 0 ≤ H) (hA : μ ^ n * H = A) (hK : 0 ≤ K)
    (he : e ≤ (5 + (μ + t) / κ ^ 2) / Q ^ 2)
    (hs : R ^ (2 * n) * (H - K * e) ≤ I)
    (hm : d⁻¹ * I ≤ M + L / Q ^ 2)
    (hu : M ≤ A * (1 + (2 ^ n + 1) / (κ ^ 2 * Q ^ 3)) + Z) :
    n * A * t / (μ * Q) - loss n A K L μ t κ / Q ^ 2 ≤ Z := by
  have hq := zero_lt_one.trans_le hQ
  have hd' : 0 < d := hd ▸ pow_pos hq n
  have ha : 0 ≤ A := hA ▸ mul_nonneg (pow_nonneg hμ.le n) hH
  obtain ⟨hr,hr'⟩ := radius_bounds hQ hd hμ ht hR hH hA
  have hR0 : 0 ≤ R ^ (2*n) := by rw [pow_mul]; positivity
  have hb : d⁻¹ * R ^ (2*n) * K * e ≤
      ((μ+t)^n * K * (5 + (μ+t)/κ^2)) / Q^2 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ d⁻¹ * R ^ (2*n) * K) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hK) (by positivity))
  have hc := (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hd'.le)).trans hm
  have hl := hu.trans (add_le_add_right (surplus n ha hQ hκ) Z)
  unfold loss
  simp only [div_eq_mul_inv] at hr hc hl hb ⊢
  linarith only [hr,hc,hl,hb]

/-- Convert the slightly stronger estimate with denominator μ Q into
the numerator and denominator in the manuscript. -/
theorem manuscript {Z : ℝ} (hQ : 1 ≤ Q) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hR : R ^ 2 = μ * Q + t) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (h : n * A * t / (μ * Q) - L / Q ^ 2 ≤ Z) :
    (n * A * t - ((μ + t) * L) / Q) / R ^ 2 ≤ Z := by
  have hq := zero_lt_one.trans_le hQ
  have hp : 0 < R ^ 2 := by rw [hR]; positivity
  apply le_trans _ h
  rw [sub_div]
  apply sub_le_sub
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  · rw [div_div]
    have := mul_le_mul_of_nonneg_right (radius_le hQ ht hR) (mul_nonneg hL hq.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end
end SedenionicHopf.ShellExpansion
