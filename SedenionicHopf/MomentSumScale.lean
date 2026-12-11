import SedenionicHopf.DampSumScale

/-!
# The target dimension scale for the planar moments of Corollary 20.20
-/

namespace SedenionicHopf.MomentSumScale

open Filter WindowDecay
open scoped Real

variable {Q μ γ : ℝ}

/-- The logarithmic loss is at most Q² throughout the range of exponents. -/
theorem log_bounds (hγ : 0 ≤ γ) (hγ' : γ ≤ 3/2) (hQ : 1 ≤ Q) (he : Real.exp 1 ≤ Q) :
    1 ≤ Real.log Q ^ γ ∧ Real.log Q ^ γ ≤ Q^2 := by
  have hp := zero_lt_one.trans_le hQ
  have hl : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le hp).mpr he
  exact ⟨Real.one_le_rpow hl hγ, (Real.rpow_le_rpow_of_exponent_le hl hγ').trans
    (DampSumScale.log_bounds hQ he).2⟩

private theorem radius (hγ : 0 ≤ γ) (hQ : 1 ≤ Q) (hu : 4 * (μ+1) ≤ Q)
    {R : ℝ} (hr : 1 ≤ R) (he : R^2 = μ*Q+1) :
    μ * (Q / Real.log Q ^ γ) ≤ R^2 / Real.log (2*R) ^ γ := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 2*R ≤ Q := le_of_sq_le_sq
    (by linarith only [he,mul_le_mul_of_nonneg_right hu hq.le,hQ]) hq.le
  have hl : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div₀ (sq_nonneg _) (by linarith only [he]) (by positivity)
    (Real.rpow_le_rpow hl.le (Real.log_le_log (by linarith) hs) hγ)

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- Compare the normalized moment with its error envelope. A remainder
of size Q⁻² times the leading exponential is absorbed at every exponent. -/
theorem lower {B κ μ b A γ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hb : 0 < b) (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hγ' : γ ≤ 3/2) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      ∀ N ε : ℝ, 0 ≤ ε →
      b * (R^2 / Real.log (2*R)^γ) * Real.exp (-(π*l*R^2/2)) ≤ N →
      N ≤ A * ε + D * ((Q⁻¹)^2 * Real.exp (-B*Q)) →
      c * (Q / Real.log Q ^ γ) * Real.exp (-B*Q) ≤ ε := by
  let c := min 1 (b * μ * Real.exp (-π) / (A + 2))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : c * (A+2) ≤ b * μ * Real.exp (-π) :=
    (le_div_iff₀ (by positivity : 0 < A+2)).mp (min_le_right _ _)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (D/c),eventually_ge_atTop (4*(μ+1))]
    with Q hsc hQ he hD' hu
  intro S R l N ε hε hlo hup
  have hp := zero_lt_one.trans_le hQ
  have hl := log_bounds hγ hγ' hQ he
  have hl' := zero_lt_one.trans_le hl.1
  let E := Real.exp (-B * Q)
  let T := Q / Real.log Q ^ γ
  let δ := c * T * E
  have he' : 0 < E := Real.exp_pos _
  have ht : 0 ≤ T := by unfold T; positivity
  have herr : D * (Q⁻¹ ^ 2 * E) ≤ δ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he'.le
    rw [inv_pow,← div_eq_mul_inv]
    change D / Q^2 ≤ c * (Q / _)
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hD')
      hl' hl.2
  have hbound : (A+2) * δ ≤ N := by
    refine le_trans ?_ hlo
    calc
      _ = c * (A+2) * (T * E) := by unfold δ; ring
      _ ≤ b * μ * Real.exp (-π) * (T * E) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = b * (μ * T) * (Real.exp (-π) * E) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (radius hγ hQ hu hsc.2.1 (Real.sq_sqrt (by positivity))) hb.le) hsc.2.2.2
        (by positivity) (mul_nonneg hb.le (div_nonneg (sq_nonneg _) (Real.rpow_nonneg
          (Real.log_nonneg (by linarith only [hsc.2.1])) _)))
  change N ≤ A * ε + D * (Q⁻¹ ^ 2 * E) at hup
  change δ ≤ ε
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A+1)
  linarith only [hbound, hup, herr, hε]

end SedenionicHopf.MomentSumScale
