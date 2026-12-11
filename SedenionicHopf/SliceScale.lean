import SedenionicHopf.RestrictScale
import SedenionicHopf.MeanScalarTransfer

/-!
# Scaling the sliced restriction estimate in Corollary 20.15

The extra factor R^(2n)/R² in the sliced bound costs at most a
constant times Q^(n−1). Dividing the planar gain by this factor
gives Q^(7/4−n) for every positive source dimension.
-/

namespace SedenionicHopf.SliceScale

open Filter WindowDecay
open scoped Real

private theorem balance (n : ℕ) {μ Q : ℝ} (hμ : 0 < μ) (hQ : 1 ≤ Q) :
    let R := Real.sqrt (μ * Q + 1)
    (R^(2*n) / R^2) * Q^(7/4 - (n:ℝ)) ≤
      ((μ+1)^n / μ) * Q^((3:ℝ)/4) := by
  intro R
  have hp := zero_lt_one.trans_le hQ
  have hr : R^2 = μ*Q+1 := Real.sq_sqrt (by positivity)
  have hu : R^2 ≤ (μ+1)*Q := by linarith only [hr,hQ]
  have hl : μ*Q ≤ R^2 := by linarith only [hr]
  have hq : Q^n * Q^(7/4 - (n:ℝ)) = Q * Q^((3:ℝ)/4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp,
      show (n:ℝ) + (7/4 - (n:ℝ)) = 3/4 + 1 by ring, Real.rpow_add hp, Real.rpow_one, mul_comm]
  calc
    _ ≤ (((μ+1)*Q)^n / (μ*Q)) * Q^(7/4 - (n:ℝ)) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (sq_nonneg _) hu n) (by positivity) hl) (by positivity)
    _ = _ := by
      rw [mul_pow, div_mul_eq_mul_div, mul_assoc, hq]
      field_simp
      ring

open private RestrictScale.radius from SedenionicHopf.RestrictScale
open private MeanScalarTransfer.saving from SedenionicHopf.MeanScalarTransfer
open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- Compare the normalized restriction lower bound with the physical L¹
estimate. Both constants and the threshold are uniform in the mass `N`
and the nonnegative mean deficit `ε`. -/
theorem lower (n : ℕ) [NeZero n] {B κ μ b A D : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hb : 0 < b) (hA : 0 ≤ A) (_hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let V := (S^2/2)^n
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      ∀ N ε : ℝ, 0 ≤ ε →
      b * R^((3:ℝ)/2) * Real.exp (-(π*l*R^2/2)) ≤ (R^(2*n)/R^2) * (N/V) →
      N ≤ A * V * ε + D * ((Q⁻¹)^(2*n) * Real.exp (-B*Q)) →
      c * Q^(7/4 - (n:ℝ)) * Real.exp (-B*Q) ≤ ε := by
  let C := (μ+1)^n / μ
  have hC : 0 < C := by unfold C; positivity
  let c := min 1 (b * μ ^ ((3:ℝ)/4) * Real.exp (-π) / ((A + 2) * C))
  have hc : 0 < c := by unfold c; positivity
  have hcoeff : c * ((A+2)*C) ≤ b * μ ^ ((3:ℝ)/4) * Real.exp (-π) :=
    (le_div_iff₀ (by positivity : 0 < (A+2)*C)).mp (min_le_right _ _)
  have hs : ∀ᶠ Q : ℝ in atTop, 2 ≤ width κ Q :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3/2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, hs, eventually_ge_atTop (D/c),
    eventually_ge_atTop (1:ℝ)] with Q hsc hS hD' hQ
  intro S V R l N ε hε hlo hup
  have hp := zero_lt_one.trans_le hQ
  have hV : 1 ≤ V := one_le_pow₀ (by nlinarith : 1 ≤ width κ Q ^ 2 / 2)
  have hv := zero_lt_one.trans_le hV
  let E := Real.exp (-B * Q)
  let δ := c * Q ^ (7/4 - (n:ℝ)) * E
  have he : 0 < E := Real.exp_pos _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have herr : D * (Q⁻¹ ^ (2*n) * E) ≤ V * δ := by
    refine le_trans ?_ (le_mul_of_one_le_left hδ hV)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he.le
    calc
      _ ≤ Q * c * Q⁻¹ ^ (2*n) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hD') (by positivity)
      _ = c * (Q * Q⁻¹ ^ (2*n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((MeanScalarTransfer.saving n hQ).trans
        (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))) hc.le
  have hbound : (A+2) * δ * V ≤ N := by
    apply (le_div_iff₀ hv).mp
    have hr : 0 < R := by unfold R; positivity
    apply le_of_mul_le_mul_left _ (by positivity : 0 < R^(2*n)/R^2)
    refine le_trans ?_ hlo
    calc
      _ = c * (A+2) * ((R^(2*n)/R^2) * Q^(7/4 - (n:ℝ))) * E := by unfold δ; ring
      _ ≤ c * (A+2) * (C * Q^((3:ℝ)/4)) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (balance n hμ hQ)
          (by positivity)) he.le
      _ = c * ((A+2)*C) * (Q ^ ((3 : ℝ)/4) * E) := by ring
      _ ≤ b * μ ^ ((3:ℝ)/4) * Real.exp (-π) * (Q ^ ((3 : ℝ)/4) * E) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = b * (μ ^ ((3:ℝ)/4) * Q ^ ((3:ℝ)/4)) * (Real.exp (-π) * E) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (RestrictScale.radius hμ hp) hb.le) hsc.2.2.2
        (by positivity) (by positivity)
  change N ≤ A * V * ε + D * (Q⁻¹ ^ (2*n) * E) at hup
  change δ ≤ ε
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (A+1)*V)
  linarith only [hbound, hup, herr, mul_nonneg hv.le hε]

end SedenionicHopf.SliceScale
