import SedenionicHopf.DampSum

/-!
# From the shell radius to the logarithm of the target dimension
-/

namespace SedenionicHopf.DampSumScale

open Filter WindowDecay
open scoped Real

variable {Q μ : ℝ}

/-- At sufficiently large dimensions, the loss lies between one and Q². -/
theorem log_bounds (hQ : 1 ≤ Q) (he : Real.exp 1 ≤ Q) :
    1 ≤ Real.log Q ^ ((3:ℝ)/2) ∧ Real.log Q ^ ((3:ℝ)/2) ≤ Q^2 := by
  have hp := zero_lt_one.trans_le hQ
  have hl : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le hp).mpr he
  refine ⟨Real.one_le_rpow hl (by norm_num),?_⟩
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow (zero_le_one.trans hl) (Real.log_le_self hp.le)
    (by norm_num : (0:ℝ) ≤ 3/2)).trans (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num))

private theorem radius (hQ : 1 ≤ Q) (hu : 4 * (μ+1) ≤ Q)
    {R : ℝ} (hr : 1 ≤ R) (he : R^2 = μ*Q+1) :
    μ * (Q / Real.log Q ^ ((3:ℝ)/2)) ≤ R^2 / Real.log (2*R) ^ ((3:ℝ)/2) := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 2*R ≤ Q := le_of_sq_le_sq
    (by linarith only [he,mul_le_mul_of_nonneg_right hu hq.le,hQ]) hq.le
  have hl : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div₀ (sq_nonneg _) (by linarith only [he]) (by positivity)
    (Real.rpow_le_rpow hl.le (Real.log_le_log (by linarith) hs) (by norm_num))

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- Compare the cubed moment estimate with the physical L¹ envelope.
A remainder of size Q⁻² times the leading exponential suffices. -/
theorem lower {B κ μ b A : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hb : 0 < b) (hA : 0 ≤ A) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let V := S^2 / 2
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      ∀ N ε : ℝ, 0 ≤ ε →
      b * (R^2 / Real.log (2*R)^((3:ℝ)/2)) * Real.exp (-(π*l*R^2/2)) ≤ N/V →
      N ≤ A * V * ε + D * ((Q⁻¹)^2 * Real.exp (-B*Q)) →
      c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-B*Q) ≤ ε := by
  let c := min 1 (b * μ * Real.exp (-π) / (A + 2))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : c * (A+2) ≤ b * μ * Real.exp (-π) :=
    (le_div_iff₀ (by positivity : 0 < A+2)).mp (min_le_right _ _)
  have hs : ∀ᶠ Q : ℝ in atTop, 2 ≤ width κ Q :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3/2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, hs, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (D/c),eventually_ge_atTop (4*(μ+1))]
    with Q hsc hS hQ he hD' hu
  intro S V R l N ε hε hlo hup
  have hp := zero_lt_one.trans_le hQ
  have hV : 1 ≤ V := by change 1 ≤ width κ Q ^ 2 / 2; nlinarith only [hS]
  have hv := zero_lt_one.trans_le hV
  have hl := log_bounds hQ he
  have hl' := zero_lt_one.trans_le hl.1
  let E := Real.exp (-B * Q)
  let T := Q / Real.log Q ^ ((3:ℝ)/2)
  let δ := c * T * E
  have he' : 0 < E := Real.exp_pos _
  have ht : 0 ≤ T := by unfold T; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have herr : D * (Q⁻¹ ^ 2 * E) ≤ V * δ := by
    refine le_trans ?_ (le_mul_of_one_le_left hδ hV)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he'.le
    rw [inv_pow,← div_eq_mul_inv]
    change D / Q^2 ≤ c * (Q / _)
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hD')
      hl' hl.2
  have hbound : (A+2) * δ * V ≤ N := by
    apply (le_div_iff₀ hv).mp
    refine le_trans ?_ hlo
    calc
      _ = c * (A+2) * (T * E) := by unfold δ; ring
      _ ≤ b * μ * Real.exp (-π) * (T * E) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = b * (μ * T) * (Real.exp (-π) * E) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (radius hQ hu hsc.2.1 (Real.sq_sqrt (by positivity))) hb.le) hsc.2.2.2
        (by positivity) (mul_nonneg hb.le (div_nonneg (sq_nonneg _) (Real.rpow_nonneg
          (Real.log_nonneg (by linarith only [hsc.2.1])) _)))
  change N ≤ A * V * ε + D * (Q⁻¹ ^ 2 * E) at hup
  change δ ≤ ε
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (A+1)*V)
  linarith only [hbound, hup, herr, mul_nonneg hv.le hε]

end SedenionicHopf.DampSumScale
