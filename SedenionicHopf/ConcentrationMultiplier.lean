import SedenionicHopf.SlopeMultiplier
import Mathlib.Data.Real.Pi.Bounds

/-!
# Loss from the optimal spectral radius

The elementary inequality exp(x) ≥ (1+x/2)² for x ≥ −1 controls the
entire profile, including its tail. A dilation estimate then transfers
the gap from the shell variable s to the squared frequency λ²s.
-/

namespace SedenionicHopf.ConcentrationMultiplier

open Filter
open scoped Real

noncomputable section

variable {A K μ κ R s Q x : ℝ}

/-- A quantitative maximum with a global constant, valid up to the
endpoint where the profile vanishes. -/
theorem profile_gap (hx : -1 ≤ x) :
    (1 + x) * Real.exp (-x) ≤ 1 - min 1 (x ^ 2) / 9 := by
  have he : (1 + x / 2) ^ 2 ≤ Real.exp x := by
    have h := Real.add_one_le_exp (x / 2)
    rw [add_comm] at h
    refine (pow_le_pow_left₀ (by linarith) h 2).trans_eq ?_
    rw [sq, ← Real.exp_add, add_halves]
  have h1 : min 1 (x ^ 2) ≤ 1 := min_le_left _ _
  have h2 : min 1 (x ^ 2) * (x + 2) ^ 2 ≤ 9 * x ^ 2 := by
    rcases le_total x 1 with h|h
    · have h3 : (x + 2) ^ 2 ≤ 9 := by nlinarith
      rw [mul_comm]
      exact mul_le_mul h3 (min_le_right _ _) (by positivity) (by norm_num)
    · have h3 : (x + 2) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
      exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans h3
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ 1 - min 1 (x ^ 2) / 9 by
    linarith only [h1]))
  linarith only [h2]

/-- The change of variable costs at most order Q⁻² on the shell. -/
theorem shift (hκ : 0 < κ) (hQ : 1 ≤ Q) (hq : (κ ^ 2)⁻¹ ≤ Q)
    (hs : 0 ≤ s) (hu : s ≤ μ * Q + 1 / π) :
    let lam := 1 + (κ ^ 2 * Q ^ 3)⁻¹
    0 ≤ lam ^ 2 * s - s ∧ lam ^ 2 * s - s ≤ (3 * (μ + 1 / π) / κ ^ 2) / Q ^ 2 := by
  intro lam
  have hp := zero_lt_one.trans_le hQ
  have h1 : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  have h2 : lam ≤ 2 := by
    have ht : (κ ^ 2 * Q ^ 3)⁻¹ ≤ 1 := by
      rw [mul_inv, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hq.trans (le_self_pow₀ hQ (by decide))
    unfold lam
    linarith
  have hs' : s ≤ (μ + 1 / π) * Q := by
    rw [add_mul]
    exact hu.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hQ))
  refine ⟨sub_nonneg.mpr (le_mul_of_one_le_left hs (one_le_pow₀ h1)),?_⟩
  calc
    _ = (lam + 1) * (κ ^ 2 * Q ^ 3)⁻¹ * s := by unfold lam; ring
    _ ≤ 3 * (κ ^ 2 * Q ^ 3)⁻¹ * ((μ + 1 / π) * Q) := by
      have : lam + 1 ≤ 3 := by linarith
      gcongr
    _ = _ := by field_simp; ring

private theorem transfer {b t : ℝ} :
    min 1 ((t + b) ^ 2) ≤ 2 * min 1 ((-π * t) ^ 2) + 2 * b ^ 2 := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg b])
  · have hp : 1 ≤ (-π) ^ 2 := by nlinarith [Real.pi_gt_three]
    have ht := le_mul_of_one_le_left (sq_nonneg t) hp
    rw [mul_pow]
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (t - b)])

private theorem penalty {E C y : ℝ} (hA : 0 < A) (hQ : 1 ≤ Q)
    (hR : R ^ 2 = μ * Q + 1 / π) (hs : s ≤ R ^ 2)
    (hy : 0 ≤ y - s ∧ y - s ≤ E / Q ^ 2) :
    A * ((R ^ 2 - s) * Real.exp (1 - π * (R ^ 2 - s))) + C / Q ≤
      A / π + (C + (A / π) * E ^ 2 / 9) / Q -
        (A / π / 18) * min 1 ((y - μ * Q) ^ 2) := by
  have hq := zero_lt_one.trans_le hQ
  let x := π * (R ^ 2 - s) - 1
  have hx : -1 ≤ x := by
    unfold x
    linarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs)]
  have he : x = -π * (s - μ * Q) := by
    unfold x
    rw [hR]
    field_simp
    ring
  have ht := transfer (t := s - μ * Q) (b := y - s)
  rw [← he, show s - μ * Q + (y - s) = y - μ * Q by ring] at ht
  have hb : (y - s) ^ 2 ≤ E ^ 2 / Q := by
    refine (pow_le_pow_left₀ hy.1 hy.2 2).trans ?_
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hq (le_self_pow₀ hQ (by decide))
  have hp : (1 + x) * Real.exp (-x) ≤
      1 + E ^ 2 / Q / 9 - min 1 ((y - μ * Q) ^ 2) / 18 := by
    exact (profile_gap hx).trans (by linarith only [ht,hb])
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ A / π by positivity)
  rw [show 1 + x = π * (R ^ 2 - s) by unfold x; ring,
    show -x = 1 - π * (R ^ 2 - s) by unfold x; ring] at hm
  calc
    _ = A / π * (π * (R ^ 2 - s) * Real.exp (1 - π * (R ^ 2 - s))) + C / Q := by
      field_simp; ring
    _ ≤ _ := (add_le_add hm (le_refl (C / Q))).trans_eq (by ring)

/-- A uniform quadratic penalty in the actual squared frequency, with
the same leading coefficient and order of remainder as in Theorem 20.11. -/
theorem upper {r : ℝ → ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hμ : 0 < μ) (hκ : 0 < κ)
    (htay : ∀ x ∈ Set.Icc (0 : ℝ) (1/2), max (r (Real.sqrt (1-x))) 0 ≤ A*x + K*x^2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ A / π ∧ 0 ≤ C ∧ ∀ᶠ Q : ℝ in atTop, ∀ R s : ℝ,
      0 < R → R ^ 2 = μ * Q + 1/π → R ^ 2 / 2 ≤ s → s ≤ R ^ 2 →
      let lam := 1 + (κ ^ 2 * Q ^ 3)⁻¹
      max (r (Real.sqrt s / R)) 0 * Real.exp (π * lam * s) ≤
        (Real.exp (π * μ * Q) / R ^ 6 *
          (A / π + C / Q - c * min 1 ((lam ^ 2 * s - μ * Q) ^ 2))) * (lam ^ 4 * s ^ 2) := by
  obtain ⟨C,hC,h⟩ := SlopeMultiplier.upper_profile hA.le hK hμ hκ htay
  let E := 3 * (μ + 1 / π) / κ ^ 2
  refine ⟨A / π / 18,C + (A / π) * E ^ 2 / 9,by positivity,
    div_le_self (by positivity) (by norm_num),by positivity,?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (κ ^ 2)⁻¹] with Q h' hQ hq
  intro R s hR he hs hu lam
  have hy := shift hκ hQ hq (le_trans (by positivity) hs) (hu.trans_eq he)
  refine (h' R s hR he hs hu).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (penalty hA hQ he hu hy)
    (by positivity)) (by positivity)

end
end SedenionicHopf.ConcentrationMultiplier
