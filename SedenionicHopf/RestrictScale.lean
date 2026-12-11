import SedenionicHopf.MeanPairLower

/-!
# Converting the planar radius to the dimension scale

The shell estimate retains the power `R^(3/2)`. At `R² = μQ + 1` this
gives `Q^(3/4)`, with the same exponential rate as the first moment.
-/

namespace SedenionicHopf.RestrictScale

open Filter WindowDecay
open scoped Real

private theorem radius {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 < Q) :
    μ ^ ((3 : ℝ)/4) * Q ^ ((3 : ℝ)/4) ≤ (Real.sqrt (μ*Q + 1)) ^ ((3 : ℝ)/2) := by
  rw [← Real.mul_rpow hμ.le hQ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1/2 : ℝ) * (3/2) = 3/4 by norm_num]
  exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (by norm_num)

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- Compare the normalized restriction lower bound with the physical L¹
estimate. Both constants and the threshold are uniform in the mass `N`
and the nonnegative mean deficit `ε`. -/
theorem lower {B κ μ b A D : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hb : 0 < b) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let V := S^2 / 2
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      ∀ N ε : ℝ, 0 ≤ ε →
      b * R^((3:ℝ)/2) * Real.exp (-(π*l*R^2/2)) ≤ N/V →
      N ≤ A * V * ε + D * ((Q⁻¹)^2 * Real.exp (-B*Q)) →
      c * Q^((3:ℝ)/4) * Real.exp (-B*Q) ≤ ε := by
  let c := min 1 (b * μ ^ ((3:ℝ)/4) * Real.exp (-π) / (A + 2))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : c * (A+2) ≤ b * μ ^ ((3:ℝ)/4) * Real.exp (-π) :=
    (le_div_iff₀ (by positivity : 0 < A+2)).mp (min_le_right _ _)
  have hs : ∀ᶠ Q : ℝ in atTop, 2 ≤ width κ Q :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3/2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)
  have hd : ∀ᶠ Q : ℝ in atTop, D ≤ c * Q ^ ((3 : ℝ)/4) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)).const_mul_atTop hc).eventually
      (eventually_ge_atTop D)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, hs, hd, eventually_ge_atTop (1:ℝ)]
    with Q hsc hS hD' hQ
  intro S V R l N ε hε hlo hup
  have hp := zero_lt_one.trans_le hQ
  have hV : 1 ≤ V := by change 1 ≤ width κ Q ^ 2 / 2; nlinarith only [hS]
  have hv := zero_lt_one.trans_le hV
  let E := Real.exp (-B * Q)
  let δ := c * Q ^ ((3 : ℝ)/4) * E
  have he : 0 < E := Real.exp_pos _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have herr : D * (Q⁻¹ ^ 2 * E) ≤ V * δ := by
    refine le_trans ?_ (le_mul_of_one_le_left hδ hV)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hD (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hQ))).trans
        hD') he.le
  have hbound : (A+2) * δ * V ≤ N := by
    apply (le_div_iff₀ hv).mp
    refine le_trans ?_ hlo
    calc
      _ = c * (A+2) * (Q ^ ((3 : ℝ)/4) * E) := by unfold δ; ring
      _ ≤ b * μ ^ ((3:ℝ)/4) * Real.exp (-π) * (Q ^ ((3 : ℝ)/4) * E) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = b * (μ ^ ((3:ℝ)/4) * Q ^ ((3:ℝ)/4)) * (Real.exp (-π) * E) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (radius hμ hp) hb.le) hsc.2.2.2
        (by positivity) (by positivity)
  change N ≤ A * V * ε + D * (Q⁻¹ ^ 2 * E) at hup
  change δ ≤ ε
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (A+1)*V)
  linarith only [hbound, hup, herr, mul_nonneg hv.le hε]

end SedenionicHopf.RestrictScale
