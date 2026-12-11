import SedenionicHopf.OuterClipped
import SedenionicHopf.OuterWindow

/-!
# Normalization of the two terms in Lemma 20.18

The root and tree terms share a single logarithmic factor. The correction
contributes the fourth root of the product of the logarithm and the
normalized input moment.
-/

namespace SedenionicHopf.OuterTree

open OuterWindow OuterClipped

noncomputable section

theorem normalize_eta {Y V A p : ℝ} (hY : 0 ≤ Y) (hV : 0 < V) (hA : 0 < A) (hp : 0 < p) :
    Y / A ^ p = V * ((V ^ (-1 / p) * Y ^ (1 / p)) / A) ^ p := by
  rw [Real.div_rpow (by positivity) hA.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hV.le, ← Real.rpow_mul hY, div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne', Real.rpow_one, Real.rpow_neg_one, ← mul_div_assoc,
    ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]

private theorem factor {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a * b = c ^ 2 * d) :
    Real.sqrt a * Real.sqrt b = c * Real.sqrt d := by
  rw [← Real.sqrt_mul ha, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

variable {D N H J C A V L x : ℝ} {m : ℕ}

private def first (D N H C : ℝ) : ℝ :=
  C * H * (mass * Real.sqrt (N * D) + 2 * Real.sqrt (mass * N * D * (2 * mass)))

private theorem clipped_le (hD : 0 < D) (hN : 0 < N) (hC : 0 ≤ C)
    (hA : 0 < A) (hV : 0 < V) (hx : 0 ≤ x) (hm : (m : ℝ) + 1 ≤ H * L) :
    estimate m A C (V * x) N (D * V) ≤ first D N H C * V * (L * A * Real.sqrt x) := by
  have hw := mass_nonneg
  have h₁ : 1 ≤ H * L := (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans hm
  have h₂ : (m : ℝ) ≤ H * L := (le_add_of_nonneg_right zero_le_one).trans hm
  have h₃ : 0 ≤ H * L := zero_le_one.trans h₁
  have hr : Real.sqrt (V * x) * Real.sqrt (N * (D * V)) =
      V * Real.sqrt (N * D * x) := factor (by positivity) hV.le (by ring)
  have hd : Real.sqrt (mass * (H * L * N * (D * V))) *
      Real.sqrt (H * L * (2 * (mass * (V * x)))) =
      H * L * V * Real.sqrt (mass * N * D * (2 * mass) * x) :=
    factor (by positivity) (mul_nonneg h₃ hV.le) (by ring)
  unfold estimate
  calc
    _ ≤ C * A * (H * L * (mass * (Real.sqrt (V * x) * Real.sqrt (N * (D * V)))) +
        2 * (Real.sqrt (mass * (H * L * N * (D * V))) *
          Real.sqrt (H * L * (2 * (mass * (V * x)))))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left (by positivity) h₁) ?_) (by positivity)
      gcongr
    _ = _ := by
      rw [hr, hd, Real.sqrt_mul (show 0 ≤ N * D by positivity),
        Real.sqrt_mul (show 0 ≤ mass * N * D * (2 * mass) by positivity), first]
      ring

private def second (D J : ℝ) : ℝ :=
  2 * Real.sqrt (D * J * Real.sqrt (mass * D * (24 * mass)))

private theorem correction_eq (hD : 0 < D) (hJ : 0 < J) (hV : 0 < V) (hL : 0 ≤ L) :
    2 * (Real.sqrt (D * V) * Real.sqrt (J *
      (Real.sqrt (mass * (D * V * L)) * Real.sqrt (24 * (mass * (V * x)))))) =
      second D J * V * Real.sqrt (Real.sqrt (L * x)) := by
  have hw := mass_nonneg
  have hi : Real.sqrt (mass * (D * V * L)) * Real.sqrt (24 * (mass * (V * x))) =
      V * Real.sqrt (mass * D * (24 * mass) * (L * x)) :=
    factor (by positivity) hV.le (by ring)
  rw [hi, Real.sqrt_mul (show 0 ≤ mass * D * (24 * mass) by positivity)]
  have he : Real.sqrt (D * V) * Real.sqrt (J * (V *
      (Real.sqrt (mass * D * (24 * mass)) * Real.sqrt (L * x)))) =
      V * Real.sqrt (D * J * Real.sqrt (mass * D * (24 * mass)) * Real.sqrt (L * x)) :=
    factor (by positivity) hV.le (by ring)
  rw [he, second,
    Real.sqrt_mul (show 0 ≤ D * J * Real.sqrt (mass * D * (24 * mass)) by positivity)]
  ring

/-- A scale-independent constant after combining the two contributions. -/
theorem scalar (hD : 0 < D) (hN : 0 < N) (hH : 0 < H) (hJ : 0 < J) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {A V L x : ℝ} {m : ℕ},
      0 < A → 0 < V → Real.log 2 ≤ L → 0 ≤ x → (m : ℝ) + 1 ≤ H * L →
      estimate m A C (V * x) N (D * V) +
        2 * (Real.sqrt (D * V) * Real.sqrt (J *
          (Real.sqrt (mass * (D * V * L)) * Real.sqrt (24 * (mass * (V * x)))))) ≤
        K * V * (L * A * Real.sqrt x + Real.sqrt (Real.sqrt (L * x))) := by
  have hw := mass_nonneg
  have h₁ : 0 ≤ first D N H C := by unfold first; positivity
  have h₂ : 0 ≤ second D J := by unfold second; positivity
  let K := first D N H C + second D J + 1
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro A V L x m hA hV hL hx hm
  have hL' := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hL
  have hK₁ : first D N H C ≤ K := by unfold K; linarith
  have hK₂ : second D J ≤ K := by unfold K; linarith
  rw [correction_eq hD hJ hV hL', mul_add (K * V)]
  refine add_le_add ((clipped_le hD hN hC hA hV hx hm).trans ?_) ?_
  · gcongr
  · gcongr

end

end SedenionicHopf.OuterTree
