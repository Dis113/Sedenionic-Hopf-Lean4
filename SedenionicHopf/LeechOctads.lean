import SedenionicHopf.LeechWords
import Mathlib.Data.Int.ModEq

/-!
# Counting the octads of the systematic Golay code

The sign vectors attached to the codewords have orthogonal columns.
Their second moment, the minimum distance, divisibility by four and
the complement involution determine the number of words of weight eight.
Only the generator columns and their separation property need finite checks.
-/

namespace SedenionicHopf.LeechOctads

open PolarizedLeechData LeechWords

private def toggle (d c : Fin 24 → ℤ) (i : Fin 24) : ℤ := (d i + c i) % 2

private theorem toggle_code {d c : Fin 24 → ℤ} (hd : code d) (hc : code c) :
    code (toggle d c) := by
  refine ⟨fun i => by unfold toggle; omega, fun i => ?_⟩
  have h₁ : d (i.natAdd 12) ≡ ∑ j, A i j * d (j.castAdd 12) [ZMOD 2] := hd.2 i
  have h₂ : c (i.natAdd 12) ≡ ∑ j, A i j * c (j.castAdd 12) [ZMOD 2] := hc.2 i
  have h (s : Finset (Fin 12)) : (∑ j ∈ s, A i j * (d (j.castAdd 12) + c (j.castAdd 12))) ≡
      ∑ j ∈ s, A i j * toggle d c (j.castAdd 12) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine Int.ModEq.add (Int.ModEq.mul_left _ ?_) ih
      simp [Int.ModEq, toggle]
  have hu := h Finset.univ
  simp only [mul_add, Finset.sum_add_distrib] at hu
  simpa only [Int.ModEq, toggle, Int.emod_emod] using (h₁.add h₂).trans hu

private theorem sum_toggle {d : Fin 24 → ℤ} (hd : code d) (f : (Fin 24 → ℤ) → ℤ) :
    ∑ c ∈ words, f (toggle d c) = ∑ c ∈ words, f c := by
  have h (c) (hc : c ∈ words) : toggle d c ∈ words :=
    (mem_words _).mpr (toggle_code hd ((mem_words c).mp hc))
  have hi (c) (hc : c ∈ words) : toggle d (toggle d c) = c := by
    funext i
    have := ((mem_words c).mp hc).1 i
    unfold toggle
    omega
  exact Finset.sum_bij' (fun c _ => toggle d c) (fun c _ => toggle d c) h h hi hi
    (fun _ _ => rfl)

private def column (k : Fin 12) : Fin 24 → ℤ :=
  fun i => generator i k

private theorem column_code (k : Fin 12) : code (column k) := by
  refine ⟨?_,fun i => ?_⟩
  · revert k
    decide +kernel
  · simp only [column, generator, Fin.append_left, Fin.append_right]
    simp

set_option maxHeartbeats 2000000 in
private theorem separate : ∀ i j : Fin 24, i ≠ j → ∃ k : Fin 12, column k i ≠ column k j := by
  decide +kernel

def sign (c : Fin 24 → ℤ) (i : Fin 24) : ℤ := 1 - 2 * c i

private theorem sign_toggle {d c : Fin 24 → ℤ} (hd : code d) (hc : code c) (i : Fin 24) :
    sign (toggle d c) i = sign d i * sign c i := by
  obtain ⟨hl,hu⟩ := hd.1 i
  obtain ⟨hl',hu'⟩ := hc.1 i
  unfold sign toggle
  interval_cases d i <;> interval_cases c i <;> norm_num

/-- The Gram matrix of the 24 coordinate signs over all codewords. -/
theorem orthogonal (i j : Fin 24) :
    ∑ c ∈ words, sign c i * sign c j = if i = j then 4096 else 0 := by
  split_ifs with hij
  · subst j
    have h (c) (hc : c ∈ words) : sign c i * sign c i = 1 := by
      obtain ⟨hl,hu⟩ := ((mem_words c).mp hc).1 i
      unfold sign
      interval_cases c i <;> norm_num
    rw [Finset.sum_congr rfl h, Finset.sum_const, card_words]
    norm_num
  obtain ⟨k,hk⟩ := separate i j hij
  have hd := column_code k
  have hm : sign (column k) i = -sign (column k) j := by
    have := hd.1 i
    have := hd.1 j
    unfold sign
    omega
  have he : sign (column k) j * sign (column k) j = 1 := by
    obtain ⟨hl,hu⟩ := hd.1 j
    unfold sign
    interval_cases column k j <;> norm_num
  have hf (c) (hc : c ∈ words) :
      sign (toggle (column k) c) i * sign (toggle (column k) c) j = -(sign c i * sign c j) := by
    rw [sign_toggle hd ((mem_words c).mp hc), sign_toggle hd ((mem_words c).mp hc),
      hm, mul_mul_mul_comm, neg_mul, he, neg_one_mul]
  have h := sum_toggle hd (fun c => sign c i * sign c j)
  rw [Finset.sum_congr rfl hf, Finset.sum_neg_distrib] at h
  omega

/-- Second moment of the sum of the coordinate signs. -/
theorem second_moment : (∑ c ∈ words, (24 - 2 * ∑ i, c i) ^ 2) = 98304 := by
  have hs (c : Fin 24 → ℤ) : 24 - 2 * ∑ i, c i = ∑ i, sign c i := by
    simp [sign, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [hs, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : Fin 24) : ∑ c ∈ words, ∑ j, sign c i * sign c j = 4096 := by
    rw [Finset.sum_comm]
    simp [orthogonal]
  simp_rw [he]
  norm_num

private theorem ones : code (fun _ => 1) := by
  unfold code
  decide +kernel

private theorem complement {c : Fin 24 → ℤ} (hc : code c) :
    (∑ i, toggle (fun _ => 1) c i) = 24 - ∑ i, c i := by
  have h (i) : toggle (fun _ => 1) c i = 1 - c i := by
    have := hc.1 i
    change (1 + c i) % 2 = 1 - c i
    omega
  simp [h, Finset.sum_sub_distrib]

private def part (c : Fin 24 → ℤ) : ℤ :=
  576 * (if (∑ i, c i) = 0 then 1 else 0) + 64 * (if (∑ i, c i) = 8 then 1 else 0)

private theorem split_weight (c) (hc : c ∈ words) :
    (24 - 2 * ∑ i, c i) ^ 2 = part c + part (toggle (fun _ => 1) c) := by
  have h := (mem_words _).mp hc
  have h₁ := weight_gap h
  have h₂ := weight_gap (toggle_code ones h)
  have h₃ := weight_dvd h
  rw [complement h] at h₂
  have hw : (∑ i, c i) = 0 ∨ (∑ i, c i) = 8 ∨ (∑ i, c i) = 12 ∨
      (∑ i, c i) = 16 ∨ (∑ i, c i) = 24 := by omega
  unfold part
  rw [complement h]
  rcases hw with he|he|he|he|he <;> rw [he] <;> norm_num

theorem zero_word : (words.filter fun c => (∑ i, c i) = 0) = {0} := by
  ext c
  rw [Finset.mem_filter, mem_words, Finset.mem_singleton]
  constructor
  · rintro ⟨hc,h⟩
    exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => (hc.1 j).1)).mp h i (Finset.mem_univ _)
  · rintro rfl
    simp [code]

theorem card_zero : (words.filter fun c => (∑ i, c i) = 0).card = 1 := by
  rw [zero_word, Finset.card_singleton]

/-- Number of octads in the code used by the explicit Leech lattice. -/
theorem card_octads : (words.filter (fun c => (∑ i, c i) = 8)).card = 759 := by
  have h := second_moment
  rw [Finset.sum_congr rfl split_weight, Finset.sum_add_distrib, sum_toggle ones part] at h
  have hs : ∑ c ∈ words, part c =
      576 + 64 * ((words.filter fun c => (∑ i, c i) = 8).card : ℤ) := by
    unfold part
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole, card_zero]
    norm_num
  omega

end SedenionicHopf.LeechOctads
