import SedenionicHopf.WindowDecay

/-!
# Scalar transfer for Theorem 20.19

The spherical estimate pays R^(2n-2). Balancing it against the R² shell
moment leaves Q^(2-n). The normalized deconvolution and the physical
error can both be absorbed uniformly in the target dimension.
-/

namespace SedenionicHopf.SphereTransfer

open Filter WindowDecay
open scoped Real

noncomputable section

private theorem balance (n : ℕ) [NeZero n] {μ Q : ℝ} (hμ : 0 < μ) (hQ : 1 ≤ Q) :
    let R := Real.sqrt (μ * Q + 1)
    R ^ (2*n-2) * Q ^ (2 - (n : ℝ)) ≤
      (Real.sqrt (μ + 1) ^ (2*n-2) / μ) * R ^ 2 := by
  intro R
  have hp := zero_lt_one.trans_le hQ
  have hr : R ≤ Real.sqrt (μ + 1) * Real.sqrt Q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hq : Real.sqrt Q ^ (2*n-2) * Q ^ (2 - (n : ℝ)) = Q := by
    have hn : 2 ≤ 2*n := by have := NeZero.pos n; omega
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
      Nat.cast_sub hn]
    push_cast
    rw [show (1 / 2 : ℝ) * (2 * n - 2) + (2 - n) = 1 by ring, Real.rpow_one]
  have hR : Q ≤ R ^ 2 / μ := by
    rw [le_div_iff₀ hμ, show R ^ 2 = μ * Q + 1 from Real.sq_sqrt (by positivity)]
    linarith
  calc
    _ ≤ (Real.sqrt (μ + 1) * Real.sqrt Q) ^ (2*n-2) * Q ^ (2 - (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (by positivity)
    _ = Real.sqrt (μ + 1) ^ (2*n-2) * Q := by rw [mul_pow, mul_assoc, hq]
    _ ≤ Real.sqrt (μ + 1) ^ (2*n-2) * (R ^ 2 / μ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

private theorem saving {n : ℕ} (hn : 2 ≤ n) {Q : ℝ} (hQ : 1 ≤ Q) :
    Q^4 * Q⁻¹ ^ (2*n) ≤ Q ^ (2 - (n : ℝ)) := by
  have hp := zero_lt_one.trans_le hQ
  calc
    _ = Q ^ (↑(4 : ℕ) + -((2*n : ℕ) : ℝ)) := by
      rw [Real.rpow_add hp, Real.rpow_natCast, Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hQ
      push_cast
      linarith only [show (2 : ℝ) ≤ n by exact_mod_cast hn]

private theorem scales {κ μ B Q : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (hBμ : B = π * μ / 2) (hQ : 1 ≤ Q) (ht : (μ + 2 + B) / κ^2 ≤ Q) :
    let S := width κ Q
    let R := Real.sqrt (μ * Q + 1)
    2 ≤ S ^ 2 ∧ Real.exp (-π) * Real.exp (-B * Q) ≤
      Real.exp (-(π * (1 + (S ^ 2)⁻¹) * R ^ 2 / 2)) := by
  intro S R
  have hq := zero_lt_one.trans_le hQ
  have hr : R ^ 2 = μ * Q + 1 := Real.sq_sqrt (by positivity)
  have hb : (μ + 2) * Q ≤ S ^ 2 := by
    rw [show S ^ 2 = κ ^ 2 * Q ^ 3 from width_sq κ hq.le]
    have hd := (div_le_iff₀ (by positivity : 0 < κ ^ 2)).mp ht
    calc
      _ ≤ Q * κ ^ 2 * Q := mul_le_mul_of_nonneg_right (by linarith) hq.le
      _ = κ ^ 2 * Q ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide)) (sq_nonneg _)
  have h2 : 2 ≤ S ^ 2 := by linarith [mul_nonneg hμ.le hq.le]
  have hpos : 0 < S ^ 2 := by linarith
  have hd : (1 + (S ^ 2)⁻¹) * R ^ 2 ≤ μ * Q + 2 := by
    rw [add_mul, one_mul, inv_mul_eq_div]
    linarith [(div_le_one hpos).mpr (by linarith : R ^ 2 ≤ S ^ 2)]
  refine ⟨h2, ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp, hBμ]
  linarith [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]

/-- The same constant works for all nonnegative deficits and all real
intermediate masses satisfying the spectral and physical inequalities. -/
theorem lower (n : ℕ) [NeZero n] (hn : 2 ≤ n) {B κ μ b A D : ℝ}
    (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hb : 0 < b) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop, ∀ ε N : ℝ, 0 ≤ ε →
      let V := (width κ Q ^ 2 / 2) ^ n
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (width κ Q ^ 2)⁻¹
      let E := Real.exp (-B * Q)
      b * R^2 * Real.exp (-(π*l*R^2/2)) ≤ R^(2*n-2) * (N/V) →
      N ≤ A*V*ε + D*((Q⁻¹)^(2*n)*E) →
      c * Q ^ (2 - (n : ℝ)) * E ≤ ε := by
  let C := Real.sqrt (μ + 1) ^ (2*n-2) / μ
  have hC : 0 < C := by unfold C; positivity
  let a := b * Real.exp (-π)
  have ha : 0 < a := by unfold a; positivity
  let c := min 1 (a / 2 / ((A + 1) * C))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc' : (A + 1) * c * C ≤ a / 2 := by
    rw [show (A + 1) * c * C = c * ((A + 1) * C) by ring]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c, hc, hc1, ?_⟩
  filter_upwards [eventually_ge_atTop ((μ+2+B) / κ^2),
    eventually_ge_atTop ((D+1) / c)] with Q hs hq
  intro ε N _ V R l E hlo hhi
  have hQ : 1 ≤ Q := le_trans ((le_div_iff₀ hc).mpr (by linarith)) hq
  have hp := zero_lt_one.trans_le hQ
  obtain ⟨hS,hexp⟩ := scales hB hκ hμ hBμ hQ hs
  have hV : 1 ≤ V := one_le_pow₀ (by linarith : 1 ≤ width κ Q ^ 2 / 2)
  have hv := zero_lt_one.trans_le hV
  have hR : 0 < R := by unfold R; positivity
  have hE : 0 < E := Real.exp_pos _
  let t := Q ^ (2 - (n : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have herr : D * (Q⁻¹ ^ (2*n) * E) ≤ V * (c * t * E) := by
    rw [← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hV)
    apply mul_le_mul_of_nonneg_right _ hE.le
    calc
      _ ≤ Q^4 * c * Q⁻¹ ^ (2*n) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [(div_le_iff₀ hc).mp hq] : D ≤ Q*c)
          (mul_le_mul_of_nonneg_right (le_self_pow₀ hQ (by decide)) hc.le)) (by positivity)
      _ = c * (Q^4 * Q⁻¹ ^ (2*n)) := by ring
      _ ≤ c * t := mul_le_mul_of_nonneg_left (saving hn hQ) hc.le
  have h : a * V * R ^ 2 * E ≤ R ^ (2*n-2) * (A * V * ε + D * (Q⁻¹ ^ (2*n) * E)) := by
    calc
      _ = (b * R^2 * (Real.exp (-π) * E)) * V := by unfold a; ring
      _ ≤ R^(2*n-2) * (N/V) * V := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans hlo) hv.le
      _ = R^(2*n-2) * N := by rw [mul_assoc, div_mul_cancel₀ _ hv.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi (by positivity)
  by_contra! he
  have hu : R ^ (2*n-2) * (A * V * ε + D * (Q⁻¹ ^ (2*n) * E)) ≤
      a / 2 * V * R ^ 2 * E := by
    calc
      _ ≤ R ^ (2*n-2) * (A * V * (c * t * E) + V * (c * t * E)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left he.le (by positivity)) herr) (by positivity)
      _ = (A + 1) * c * (R ^ (2*n-2) * t) * V * E := by ring
      _ ≤ (A + 1) * c * (C * R ^ 2) * V * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (balance n hμ hQ) (by positivity)) hv.le) hE.le
      _ = (A + 1) * c * C * (V * R ^ 2 * E) := by ring
      _ ≤ a / 2 * (V * R ^ 2 * E) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge (h.trans hu)) (by gcongr; linarith)

end
end SedenionicHopf.SphereTransfer
