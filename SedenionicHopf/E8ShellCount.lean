import Mathlib.Tactic

/-!
# Counting short E₈ vectors in doubled real coordinates

In these coordinates the norm equation is a sum of eight squares equal
to eight. Each coordinate belongs to {−2,0,2} or each belongs to {−1,1}.
A recurrence in the dimension keeps the remaining squared length and
the residue of the coordinate sum modulo four.
-/

namespace SedenionicHopf.E8ShellCount

noncomputable section

private def digits (p : ℤ) : Finset ℤ :=
  if p = 0 then {0,-2,2} else {-1,1}

private def words (n : ℕ) (p k s : ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => digits p)).filter fun v =>
    (∑ i, v i ^ 2) = k ∧ (∑ i, v i) % 4 = s % 4

private theorem mem_words {n : ℕ} (p k s : ℤ) (v : Fin n → ℤ) :
    v ∈ words n p k s ↔ (∀ i, v i ∈ digits p) ∧
      (∑ i, v i ^ 2) = k ∧ (∑ i, v i) % 4 = s % 4 := by
  rw [words, Finset.mem_filter, Fintype.mem_piFinset]

private theorem card_succ (n : ℕ) (p k s : ℤ) :
    (words (n+1) p k s).card =
      ∑ z ∈ digits p, (words n p (k - z ^ 2) (s - z)).card := by
  let e := (Fin.consEquiv (n := n) fun _ => ℤ).symm.trans
    (Equiv.sigmaEquivProd ℤ (Fin n → ℤ)).symm
  rw [← Finset.card_sigma (σ := fun _ => Fin n → ℤ)]
  apply Finset.card_bijective e e.bijective
  intro v
  rw [mem_words, Finset.mem_sigma]
  change _ ↔ v 0 ∈ digits p ∧ (fun i : Fin n => v i.succ) ∈ words n p (k - v 0 ^ 2) (s - v 0)
  rw [mem_words, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_succ v]
  rw [and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

private theorem card_zero (p k s : ℤ) :
    (words 0 p k s).card = if k = 0 ∧ s % 4 = 0 then 1 else 0 := by
  have he : words 0 p k s = if k = 0 ∧ s % 4 = 0 then {0} else ∅ := by
    ext v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [mem_words]
    split <;> simp [hv] <;> omega
  rw [he]
  split <;> simp

private def count : ℕ → ℤ → ℤ → ℤ → ℕ
  | 0, _, k, s => if k = 0 ∧ s % 4 = 0 then 1 else 0
  | n+1, p, k, s =>
    if k < 0 then 0 else
    if p = 0 then
      count n p k s + (count n p (k - 4) (s + 2) + count n p (k - 4) (s - 2))
    else count n p (k - 1) (s + 1) + count n p (k - 1) (s - 1)

private theorem card_words (n : ℕ) (p k s : ℤ) : (words n p k s).card = count n p k s := by
  induction n generalizing k s with
  | zero => exact card_zero _ _ _
  | succ n ih =>
    rw [count]
    split
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_not_mem
      intro v hv
      have hk := (mem_words _ _ _ _).mp hv
      exact (not_le_of_gt ‹k < 0›) (hk.2.1 ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [card_succ, digits]
    split <;> norm_num [Finset.sum_insert, ih]

/-- All doubled real coordinates at squared length eight. -/
def vectors : Finset (Fin 8 → ℤ) := words 8 0 8 0 ∪ words 8 1 8 0

theorem mem_vectors (v : Fin 8 → ℤ) :
    v ∈ vectors ↔ (∑ i, v i ^ 2) = 8 ∧ (∑ i, v i) % 4 = 0 ∧
      ∀ i, v i % 2 = v 0 % 2 := by
  rw [vectors, Finset.mem_union, mem_words, mem_words]
  have h0 (i) : v i ∈ digits 0 ↔ v i = 0 ∨ v i = -2 ∨ v i = 2 := by simp [digits]
  have h1 (i) : v i ∈ digits 1 ↔ v i = -1 ∨ v i = 1 := by simp [digits]
  constructor
  · rintro (⟨h,hk,hs⟩|⟨h,hk,hs⟩) <;> refine ⟨hk,hs,fun i => ?_⟩
    · have := (h0 0).mp (h 0); have := (h0 i).mp (h i); omega
    · have := (h1 0).mp (h 0); have := (h1 i).mp (h i); omega
  · rintro ⟨hk,hs,h⟩
    have hb (i) : -2 ≤ v i ∧ v i ≤ 2 := by
      have hle : v i ^ 2 ≤ 8 :=
        (Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)).trans_eq hk
      constructor
      · by_contra! hl
        have : v i ≤ -3 := by omega
        nlinarith
      · by_contra! hl
        have : 3 ≤ v i := by omega
        nlinarith
    by_cases hp : v 0 % 2 = 0
    · left
      exact ⟨fun i => (h0 i).mpr (by have := hb i; have := h i; omega),hk,hs⟩
    · right
      exact ⟨fun i => (h1 i).mpr (by have := hb i; have := h i; omega),hk,hs⟩

theorem card_vectors : vectors.card = 240 := by
  have hd : Disjoint (words 8 0 8 0) (words 8 1 8 0) := by
    rw [Finset.disjoint_left]
    intro v he ho
    have h := ((mem_words _ _ _ _).mp he).1 0
    have h' := ((mem_words _ _ _ _).mp ho).1 0
    norm_num [digits] at h h'
    omega
  rw [vectors, Finset.card_union_of_disjoint hd, card_words, card_words]
  have he : count 8 0 8 0 = 112 := by decide +kernel
  have ho : count 8 1 8 0 = 128 := by decide +kernel
  rw [he,ho]

end
end SedenionicHopf.E8ShellCount
