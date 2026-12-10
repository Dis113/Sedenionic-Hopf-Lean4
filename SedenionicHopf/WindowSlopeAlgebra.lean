import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Recover the local slope from two bounds on the same annular energy

Keep the leading coefficient when passing to square roots. The window
volume cancels and the relative errors from centering and differentiating
the window contribute only to the additive loss in the coefficient.
-/

namespace SedenionicHopf.WindowSlopeAlgebra

open Filter
open scoped Real

noncomputable section

variable {μ c D L H K Q E X M V R B : ℝ}

private theorem spectrum (hμ : 0 < μ) (hc : 0 < c) (hD : 0 ≤ D)
    (hQ : 0 < Q) (hQD : D / c ≤ Q) (hR : R ^ 2 = μ * Q + 1 / π)
    (hX : (c - D / Q) * R ^ 4 * Real.exp (-2 * B * Q) ≤ X) :
    (π * μ * Real.sqrt c * Q - π * μ * (D / Real.sqrt c)) * Real.exp (-B * Q) ≤
      π * Real.sqrt X := by
  have hs := Real.sqrt_pos.mpr hc
  have hd : 0 ≤ c - D / Q := by
    rw [sub_nonneg, div_le_iff₀ hQ]
    exact ((div_le_iff₀ hc).mp hQD).trans_eq (mul_comm _ _)
  have ht : Real.sqrt c - D / Real.sqrt c / Q ≤ Real.sqrt (c - D / Q) := by
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = c - D / Q := by
        rw [sub_mul, ← sq, Real.sq_sqrt hc.le, div_mul_eq_mul_div,
          div_mul_cancel₀ _ hs.ne']
      _ = Real.sqrt (c - D / Q) * Real.sqrt (c - D / Q) :=
        (Real.mul_self_sqrt hd).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sub_le_self _ (by positivity))) (Real.sqrt_nonneg _)
  have hr : μ * Q ≤ R ^ 2 := hR ▸ le_add_of_nonneg_right (by positivity)
  have hroot : Real.sqrt (c - D / Q) * R ^ 2 * Real.exp (-B * Q) ≤ Real.sqrt X := by
    have ha := Real.sqrt_le_sqrt hX
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring,
      show Real.exp (-2 * B * Q) = Real.exp (-B * Q) ^ 2 by
        rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hd, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos _).le] at ha
    exact ha
  calc
    _ = π * ((Real.sqrt c - D / Real.sqrt c / Q) * (μ * Q) * Real.exp (-B * Q)) := by
      rw [sub_mul _ _ (μ * Q), mul_comm μ Q, ← mul_assoc (_ / Q) Q μ, div_mul_cancel₀ _ hQ.ne']
      ring
    _ ≤ π * (Real.sqrt (c - D / Q) * R ^ 2 * Real.exp (-B * Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul ht hr (by positivity) (Real.sqrt_nonneg _)) (Real.exp_pos _).le) Real.pi_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot Real.pi_pos.le

private theorem error_factor (hL : 0 ≤ L) (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
    (1 + L / (Q * Real.sqrt Q)) * (1 + H / Q) ≤ 1 + (L + H + L * H) / Q := by
  have hp := zero_lt_one.trans_le hQ
  have hs : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt hQ
  have hh : H / Q ≤ H := div_le_self hH hQ
  calc
    _ ≤ (1 + L / Q) * (1 + H / Q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact add_le_add le_rfl (div_le_div_of_nonneg_left hL hp
        (le_mul_of_one_le_right hp.le hs))
    _ = 1 + (L + H + L * (H / Q)) / Q := by ring
    _ ≤ _ := by gcongr

/-- Cancel the Gaussian volume and combine the centering and window losses. -/
theorem metric (hL : 0 ≤ L) (hH : 0 ≤ H) (hQ : 1 ≤ Q)
    (hE : 0 ≤ E) (hV : 0 < V) (hm : M ≤ (1 + H / Q) * V * E ^ 2)
    (hw : π * Real.sqrt V * Real.sqrt X ≤
      (1 + L / (Q * Real.sqrt Q)) * Real.sqrt M +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q)) :
    π * Real.sqrt X ≤ (1 + (L + H + L * H) / Q) * E + K * Q⁻¹ * Real.exp (-B * Q) := by
  have hp := zero_lt_one.trans_le hQ
  have ht : 1 ≤ 1 + H / Q := le_add_of_nonneg_right (by positivity)
  have hm' : Real.sqrt M ≤ (1 + H / Q) * Real.sqrt V * E := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hV.le]
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide)) hV.le) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hV)
  calc
    _ = π * Real.sqrt V * Real.sqrt X := by ring
    _ ≤ _ := hw
    _ ≤ (1 + L / (Q * Real.sqrt Q)) * ((1 + H / Q) * Real.sqrt V * E) +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) :=
      add_le_add (mul_le_mul_of_nonneg_left hm' (by positivity)) le_rfl
    _ = ((1 + L / (Q * Real.sqrt Q)) * (1 + H / Q)) * (Real.sqrt V * E) +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) := by ring
    _ ≤ (1 + (L + H + L * H) / Q) * (Real.sqrt V * E) +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) :=
      add_le_add (mul_le_mul_of_nonneg_right (error_factor hL hH hQ) (by positivity)) le_rfl
    _ = _ := by ring

private theorem absorb {A P J Z : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hZ : 0 ≤ Z)
    (h : (A * Q - J) * Z ≤ (1 + P / Q) * E + K * Q⁻¹ * Z) :
    (A - (J + K + P * A) / Q) * Q * Z ≤ E := by
  have hp := zero_lt_one.trans_le hQ
  have hk : K * Q⁻¹ * Z ≤ K * Z := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ hQ)) hZ
  let F := J + K + P * A
  have ht : 0 ≤ P / Q * F * Z := by unfold F; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 1 + P / Q by positivity)
  calc
    _ = (A * Q - J) * Z - K * Z - P / Q * F * Z := by
      unfold F
      field_simp
      ring
    _ ≤ _ := by linarith only [ht,h,hk]

/-- A uniform loss in the local coefficient, independent of the map,
the window volume, and the exponential rate. -/
theorem local_lower (hμ : 0 < μ) (hc : 0 < c) (hD : 0 ≤ D)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ Q : ℝ in atTop, ∀ E X M V R B : ℝ,
      0 ≤ E → 0 ≤ M → 0 < V → R ^ 2 = μ * Q + 1 / π →
      (c - D / Q) * R ^ 4 * Real.exp (-2 * B * Q) ≤ X →
      M ≤ (1 + H / Q) * V * E ^ 2 →
      π * Real.sqrt V * Real.sqrt X ≤ (1 + L / (Q * Real.sqrt Q)) * Real.sqrt M +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) →
      (π * μ * Real.sqrt c - F / Q) * Q * Real.exp (-B * Q) ≤ E := by
  refine ⟨π * μ * (D / Real.sqrt c) + K + (L + H + L * H) * (π * μ * Real.sqrt c),
    by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (D / c)] with Q hQ hQD
  intro E X M V R B hE _hM hV hR hX hm hw
  have lo := spectrum hμ hc hD (zero_lt_one.trans_le hQ) hQD hR hX
  have hi := metric hL hH hQ hE hV hm hw
  exact absorb (by positivity) (by positivity) (by positivity) hK hQ
    (Real.exp_pos _).le (lo.trans hi)

end
end SedenionicHopf.WindowSlopeAlgebra
