import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The loss of volume in choosing a window center

A direct Bernoulli estimate gives a first-order upper bound on the
inverse fraction of admissible centers, with an explicit threshold.
-/

namespace SedenionicHopf.WindowVolumeRatio

noncomputable section

/-- The permitted centers form a nonempty ball and their inverse volume
fraction is at most `1 + 80 n √n / Q` as soon as `Q ≥ 80 n √n`. -/
theorem ratio_le {n : ℕ} [NeZero n] {Q : ℝ}
    (hQ : 80 * n * Real.sqrt (n : ℝ) ≤ Q) :
    0 < Q ∧ 20 * Real.sqrt (n : ℝ) * Q ^ 2 < Q ^ 3 ∧
      (Q ^ 3 / (Q ^ 3 - 20 * Real.sqrt (n : ℝ) * Q ^ 2)) ^ (2 * n) ≤
        1 + 80 * n * Real.sqrt (n : ℝ) / Q := by
  let a := 20 * Real.sqrt (n : ℝ)
  let m := 2 * n
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' := zero_lt_one.trans_le hn
  have ha : 0 < a := by unfold a; positivity
  have he : 80 * n * Real.sqrt (n : ℝ) = 2 * (m : ℝ) * a := by
    dsimp [m,a]
    push_cast
    ring
  rw [he] at hQ ⊢
  have hm : 2 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
  have hqa : a < Q := by nlinarith
  have hq := ha.trans hqa
  have hlarge : a * Q ^ 2 < Q ^ 3 := by
    simpa only [show Q ^ 3 = Q * Q ^ 2 by ring] using
      mul_lt_mul_of_pos_right hqa (pow_pos hq 2)
  refine ⟨hq,hlarge,?_⟩
  let x := a / Q
  have h0 : 0 ≤ x := div_nonneg ha.le hq.le
  have h1 : x < 1 := (div_lt_one hq).mpr hqa
  have hm1 : (m : ℝ) * x ≤ 1 / 2 := by
    rw [show (m : ℝ) * x = m * a / Q by unfold x; ring]
    exact (div_le_iff₀ hq).mpr (by linarith)
  have hc : 2 * m * a / Q = 2 * (m : ℝ) * x := by unfold x; ring
  have hr : Q ^ 3 / (Q ^ 3 - a * Q ^ 2) = (1 - x)⁻¹ := by
    have hsub : 0 < Q ^ 3 - a * Q ^ 2 := by linarith
    have hpos : 0 < 1 - x := by linarith
    rw [div_eq_iff hsub.ne', inv_mul_eq_div, eq_div_iff hpos.ne']
    unfold x
    field_simp
    ring
  change (Q ^ 3 / (Q ^ 3 - a * Q ^ 2)) ^ m ≤ 1 + 2 * m * a / Q
  rw [hr, hc, inv_pow, inv_le_iff_one_le_mul₀ (pow_pos (sub_pos.mpr h1) m)]
  have hber : 1 - m * x ≤ (1 - x) ^ m := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) m
  have hlow : 1 ≤ (1 - (m : ℝ) * x) * (1 + 2 * m * x) := by
    have hp : 0 ≤ m * x := by positivity
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hm1)]
  rw [mul_comm (1 + _)]
  exact hlow.trans (mul_le_mul_of_nonneg_right hber (by positivity))

end
end SedenionicHopf.WindowVolumeRatio
