import SedenionicHopf.OuterTree
import Mathlib.Algebra.Order.Chebyshev

/-!
# Frequency estimates for the dyadic tree in Lemma 20.18

At one frequency the overlap count bounds the sum of the block squares
on each level. In angular order, a half-plane indicator can have at most
one change in the sector. This bounds the sum of the jump squares at
that frequency on each level independently of the number of packets.
-/

namespace SedenionicHopf.OuterTree

open Finset

noncomputable section

private theorem sum_rect (f : ℕ → ℝ) (n d : ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range d, f (k * d + i)) = ∑ i ∈ range (n * d), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem block_mem {m j k i : ℕ} (hj : j ≤ m) (hk : k ∈ range (2 ^ (m - j)))
    (hi : i ∈ range (2 ^ j)) : k * 2 ^ j + i ∈ range (2 ^ m) := by
  apply mem_range.mpr
  calc
    _ < k * 2 ^ j + 2 ^ j := Nat.add_lt_add_left (mem_range.mp hi) _
    _ = (k + 1) * 2 ^ j := (Nat.succ_mul _ _).symm
    _ ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ (mem_range.mp hk)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]

private theorem block_le {m j k : ℕ} (a : ℕ → ℂ) {N : ℝ}
    (hN : (((range (2 ^ m)).filter fun i => a i ≠ 0).card : ℝ) ≤ N)
    (hj : j ≤ m) (hk : k ∈ range (2 ^ (m - j))) :
    ‖block a j k‖ ^ 2 ≤ N * ∑ i ∈ range (2 ^ j), ‖a (k * 2 ^ j + i)‖ ^ 2 := by
  let g := fun i => a (k * 2 ^ j + i)
  let t := (range (2 ^ j)).filter fun i => g i ≠ 0
  have ht : t ⊆ range (2 ^ j) := filter_subset _ _
  have hc : (t.card : ℝ) ≤ N := by
    refine le_trans (Nat.cast_le.mpr ?_) hN
    refine card_le_card_of_injOn (fun i => k * 2 ^ j + i) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨block_mem hj hk (ht hi), (mem_filter.mp hi).2⟩
    · intro i _ l _ he
      exact Nat.add_left_cancel he
  have he : ∑ i ∈ t, g i = block a j k := by
    refine sum_subset ht fun i hi ht' => ?_
    by_contra h
    exact ht' (mem_filter.mpr ⟨hi, h⟩)
  rw [← he]
  calc
    _ ≤ (∑ i ∈ t, ‖g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t.card : ℝ) * ∑ i ∈ t, ‖g i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul hc (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hc)

/-- Bound for all the blocks of one fixed length at a single frequency. -/
theorem F_level_le {m j : ℕ} (a : ℕ → ℂ) {N : ℝ}
    (hN : (((range (2 ^ m)).filter fun i => a i ≠ 0).card : ℝ) ≤ N) (hj : j ≤ m) :
    (∑ k ∈ range (2 ^ (m - j)), ‖block a j k‖ ^ 2) ≤
      N * ∑ i ∈ range (2 ^ m), ‖a i‖ ^ 2 := by
  refine (sum_le_sum fun _ hk => block_le a hN hj hk).trans_eq ?_
  rw [← mul_sum, sum_rect (fun i => ‖a i‖ ^ 2), ← pow_add, Nat.sub_add_cancel hj]

theorem Fsq_le (m : ℕ) (a : ℕ → ℂ) {N : ℝ}
    (hN : (((range (2 ^ m)).filter fun i => a i ≠ 0).card : ℝ) ≤ N) :
    Fsq m a ≤ (m + 1 : ℝ) * N * ∑ i ∈ range (2 ^ m), ‖a i‖ ^ 2 := by
  refine (sum_le_sum fun j hj => F_level_le a hN (Nat.le_of_lt_succ (mem_range.mp hj))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, mul_assoc]

/-- Of two ordered intervals, at least one has equal endpoint indicators. -/
def OneChange (m : ℕ) (p : ℕ → Prop) : Prop :=
  ∀ ⦃a b c d : ℕ⦄, a ≤ b → b ≤ c → c ≤ d → d < 2 ^ m →
    (p a ↔ p b) ∨ (p c ↔ p d)

theorem oneChange_of_monotone {m : ℕ} {p : ℕ → Prop}
    (hp : MonotoneOn p (Set.Iio (2 ^ m))) : OneChange m p := by
  intro a b c d hab hbc hcd hd
  have hc : c < 2 ^ m := hcd.trans_lt hd
  have hb : b < 2 ^ m := hbc.trans_lt hc
  have ha : a < 2 ^ m := hab.trans_lt hb
  by_cases h : p b
  · exact Or.inr ⟨hp hc hd hcd, fun _ => hp hb hc hbc h⟩
  · exact Or.inl ⟨hp ha hb hab, fun h' => (h h').elim⟩

theorem oneChange_of_antitone {m : ℕ} {p : ℕ → Prop}
    (hp : AntitoneOn p (Set.Iio (2 ^ m))) : OneChange m p := by
  intro a b c d hab hbc hcd hd
  have hc : c < 2 ^ m := hcd.trans_lt hd
  have hb : b < 2 ^ m := hbc.trans_lt hc
  have ha : a < 2 ^ m := hab.trans_lt hb
  by_cases h : p c
  · exact Or.inl ⟨fun _ => hp hb hc hbc h, hp ha hb hab⟩
  · exact Or.inr ⟨fun h' => (h h').elim, hp hc hd hcd⟩

/-- Two distinct parents at a fixed level cannot both carry a nonzero jump. -/
private theorem jump_zero {m j k l : ℕ} {w : ℕ → ℂ} {z : ℂ} {p : ℕ → Prop}
    (hp : OneChange m p) (hw : ∀ i ∈ range (2 ^ m), (p i → w i = z) ∧ (¬ p i → w i = 0))
    (hj : j < m) (hk : k ∈ range (2 ^ (m - (j + 1))))
    (hl : l ∈ range (2 ^ (m - (j + 1)))) (h : k < l) :
    jump w j k = 0 ∨ jump w j l = 0 := by
  have he (i : ℕ) (hi : i ∈ range (2 ^ (m - (j + 1))))
      (heq : p (2 * i * 2 ^ j) ↔ p ((2 * i + 1) * 2 ^ j)) : jump w j i = 0 := by
    obtain ⟨ha, hb⟩ := child_mem hj hi
    apply sub_eq_zero.mpr
    by_cases hi' : p (2 * i * 2 ^ j)
    · exact ((hw _ hb).1 (heq.mp hi')).trans ((hw _ ha).1 hi').symm
    · exact ((hw _ hb).2 (mt heq.mpr hi')).trans ((hw _ ha).2 hi').symm
  apply Or.imp (he k hk) (he l hl)
  exact hp (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega)) (mem_range.mp (child_mem hj hl).2)

theorem S_level_le {m j : ℕ} (w : ℕ → ℂ) (z : ℂ) (p : ℕ → Prop) (hp : OneChange m p)
    (hw : ∀ i ∈ range (2 ^ m), (p i → w i = z) ∧ (¬ p i → w i = 0)) (hj : j < m) :
    (∑ k ∈ range (2 ^ (m - (j + 1))), ‖jump w j k‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  by_cases h : ∃ k ∈ range (2 ^ (m - (j + 1))), jump w j k ≠ 0
  · obtain ⟨k, hk, hne⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · obtain ⟨ha, hb⟩ := child_mem hj hk
      have hz (i : ℕ) (hi : i ∈ range (2 ^ m)) : w i = z ∨ w i = 0 :=
        (em (p i)).imp (hw i hi).1 (hw i hi).2
      unfold jump
      rcases hz _ ha with ha'|ha' <;> rcases hz _ hb with hb'|hb' <;>
        simp [ha', hb', sq_nonneg]
    · intro l hl hne'
      have hl' : jump w j l = 0 := by
        rcases lt_or_gt_of_ne hne' with hlt|hlt
        · exact (jump_zero hp hw hj hl hk hlt).resolve_right hne
        · exact (jump_zero hp hw hj hk hl hlt).resolve_left hne
      simp [hl']
  · push_neg at h
    rw [sum_eq_zero fun k hk => by simp [h k hk]]
    exact sq_nonneg _

theorem Ssq_le (m : ℕ) (w : ℕ → ℂ) (z : ℂ) (p : ℕ → Prop) (hp : OneChange m p)
    (hw : ∀ i ∈ range (2 ^ m), (p i → w i = z) ∧ (¬ p i → w i = 0)) :
    Ssq m w ≤ m * ‖z‖ ^ 2 := by
  refine (sum_le_sum fun j hj => S_level_le w z p hp hw (mem_range.mp hj)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end

end SedenionicHopf.OuterTree
