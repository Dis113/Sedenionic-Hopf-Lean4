import SedenionicHopf.WindowNorm

/-!
# Finite iteration of the frequency-band commutator

Each step creates first and second directional derivatives of the
window. For the inner steps we keep one inverse power of Q and discard
the extra frequency gain. In the outermost step we keep that gain,
as well as the exact coefficient of the undifferentiated window.
-/

namespace SedenionicHopf.WindowIteration

open EuclideanWirtinger WindowNorm
open scoped Real

noncomputable section

variable {n : ℕ} {A : Set (Source n)}
  {F : List (Source n) → Source n → ℝ} {C D Q M P : ℝ}

def cost (C D : ℝ) : ℕ → ℝ
  | 0 => C
  | m + 1 => C + D * cost C D m

theorem cost_nonneg (hC : 0 ≤ C) (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ cost C D m := by
  induction m with
  | zero => exact hC
  | succ m ih => exact add_nonneg hC (mul_nonneg hD ih)

private theorem advance {K r a : ℝ} (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hr : 0 ≤ r) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    C * r * M + D / Real.sqrt Q * (K * (r * Q⁻¹) * (M + a * P)) ≤
      (C + D * K) * r * (M + a * Q⁻¹ * P) := by
  have hq := zero_lt_one.trans_le hQ
  have hd : D / Real.sqrt Q ≤ D :=
    div_le_self hD (Real.one_le_sqrt.mpr hQ)
  have hm := mul_le_of_le_one_left hM (inv_le_one_of_one_le₀ hQ)
  calc
    _ ≤ C * r * M + D * (K * (r * Q⁻¹) * (M + a * P)) := by gcongr
    _ = C * r * M + D * K * r * (Q⁻¹ * M + a * Q⁻¹ * P) := by ring
    _ ≤ C * r * (M + a * Q⁻¹ * P) + D * K * r * (M + a * Q⁻¹ * P) := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

private theorem descend (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hP : 0 ≤ P) {k : ℕ}
    (hbase : ∀ l : List (Source n), l.length ≤ k → (∀ u ∈ l, ‖u‖ ≤ 1) →
      Bound A (F l) (C * (Q⁻¹) ^ l.length * P))
    (hstep : ∀ l : List (Source n), l.length ≤ k → (∀ u ∈ l, ‖u‖ ≤ 1) →
      ∀ b : ℝ, (∀ u : Source n, ‖u‖ ≤ 1 → Bound A (F (u :: l)) b) →
      (∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → Bound A (F (u :: w :: l)) b) →
      Bound A (F l) (C * (Q⁻¹) ^ l.length * M + D / Real.sqrt Q * b))
    (m : ℕ) (l : List (Source n)) (hl : l.length + 2 * m ≤ k) (hu : ∀ u ∈ l, ‖u‖ ≤ 1) :
    Bound A (F l) (cost C D m * (Q⁻¹) ^ l.length * (M + (Q⁻¹) ^ m * P)) := by
  have hq := zero_lt_one.trans_le hQ
  induction m generalizing l with
  | zero =>
    simp only [cost, pow_zero, one_mul]
    exact weaken (hbase l (by omega) hu)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM) (by positivity))
  | succ m ih =>
    have hK := cost_nonneg hC hD m
    rw [cost, pow_succ _ m]
    refine weaken (hstep l (by omega) hu _ ?_ ?_)
      (advance hQ hD hC hM hP (by positivity) (by positivity) hK)
    · intro u hu'
      simpa only [List.length_cons, pow_succ _ l.length] using
        ih (u :: l) (by simp only [List.length_cons]; omega) (by simp [hu']; exact hu)
    · intro u w hu' hw
      refine weaken (ih (u :: w :: l) (by simp only [List.length_cons]; omega)
        (by simp [hu',hw]; exact hu)) ?_
      simp only [List.length_cons, pow_succ _ l.length, pow_succ _ (l.length + 1)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hQ)

/-- The outermost application uses the sharper main term M. The
terminal estimate costs P, which can grow by any fixed power of Q. -/
theorem iterate (m : ℕ) (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hbase : ∀ l : List (Source n), l.length ≤ 2 * (m + 1) → (∀ u ∈ l, ‖u‖ ≤ 1) →
      Bound A (F l) (C * (Q⁻¹) ^ l.length * P))
    (hstep : ∀ l : List (Source n), l.length ≤ 2 * (m + 1) → (∀ u ∈ l, ‖u‖ ≤ 1) →
      ∀ b : ℝ, (∀ u : Source n, ‖u‖ ≤ 1 → Bound A (F (u :: l)) b) →
      (∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → Bound A (F (u :: w :: l)) b) →
      Bound A (F l) (C * (Q⁻¹) ^ l.length * M + D / Real.sqrt Q * b))
    (hroot : ∀ b : ℝ, (∀ u : Source n, ‖u‖ ≤ 1 → Bound A (F [u]) b) →
      (∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → Bound A (F [u,w]) b) →
      Bound A (F []) (M + D / Real.sqrt Q * b)) :
    Bound A (F []) (M + D * cost C D m / (Q * Real.sqrt Q) * (M + (Q⁻¹) ^ m * P)) := by
  have hq := zero_lt_one.trans_le hQ
  have h := descend hQ hC hD hM hP hbase hstep m
  rw [show D * cost C D m / (Q * Real.sqrt Q) * (M + (Q⁻¹) ^ m * P) =
    D / Real.sqrt Q * (cost C D m * Q⁻¹ * (M + (Q⁻¹) ^ m * P)) by ring]
  apply hroot
  · intro u hu
    simpa using h [u] (by simp; omega) (by simp [hu])
  · intro u w hu hw
    refine weaken (h [u,w] (by simp; omega) (by simp [hu,hw])) ?_
    simp only [List.length_cons, List.length_nil]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (cost_nonneg hC hD _)
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hQ)

end
end SedenionicHopf.WindowIteration
