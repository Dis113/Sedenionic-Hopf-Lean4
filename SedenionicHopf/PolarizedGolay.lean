import SedenionicHopf.PolarizedLeechData
import Mathlib.Data.Int.ModEq

/-!
# Minimum weight of the systematic binary Golay code

If a word has weight below eight, one of its two halves has at most
three nonzero bits. The two halves are interchangeable because the
explicit matrix A is its own inverse modulo two. The finite checks below
concern only single columns, pairs and triples of columns.
-/

namespace SedenionicHopf.PolarizedGolay

open PolarizedLeechData

private def transform (c : Fin 12 → ℤ) (i : Fin 12) := ∑ j, A i j * c j

private def weight (c : Fin 12 → ℤ) : ℤ := ∑ i, c i % 2

private def support (c : Fin 12 → ℤ) := Finset.univ.filter (fun i => c i % 2 = 1)

private theorem weight_eq_card (c : Fin 12 → ℤ) : weight c = (support c).card := by
  rw [weight, support, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> omega

private theorem sum_mod {f g : Fin 12 → ℤ} (h : ∀ j, f j ≡ g j [ZMOD 2]) :
    ∀ s : Finset (Fin 12), ∑ j ∈ s, f j ≡ ∑ j ∈ s, g j [ZMOD 2] := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (h i).add ih

set_option maxHeartbeats 2000000 in
private theorem matrix_square :
    ∀ i j : Fin 12, (∑ k, A i k * A k j) % 2 = (if i = j then 1 else 0 : ℤ) % 2 := by
  decide +kernel

private theorem weight_involution (c : Fin 12 → ℤ) :
    weight (transform (transform c)) = weight c := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [transform, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have h (j : Fin 12) : (∑ k, A i k * A k j) ≡ (if i = j then 1 else 0 : ℤ) [ZMOD 2] :=
    matrix_square i j
  have hh := sum_mod (fun j => (h j).mul_right (c j)) Finset.univ
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hh
  exact hh

private theorem weight_columns (c : Fin 12 → ℤ) :
    weight (transform c) = ∑ i, (∑ j ∈ support c, A i j) % 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [support, Finset.sum_filter]
  apply sum_mod
  intro j
  have h : c j ≡ (if c j % 2 = 1 then 1 else 0 : ℤ) [ZMOD 2] := by
    rw [Int.ModEq]
    split <;> omega
  simpa only [mul_ite, mul_one, mul_zero] using h.mul_left (A i j)

set_option maxHeartbeats 2000000 in
private theorem single_weight : ∀ a : Fin 12, 7 ≤ ∑ i, A i a % 2 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem pair_weight : ∀ a b : Fin 12, a ≠ b → 6 ≤ ∑ i, (A i a + A i b) % 2 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem triple_weight : ∀ a b c : Fin 12, a ≠ b → a ≠ c → b ≠ c →
    5 ≤ ∑ i, (A i a + (A i b + A i c)) % 2 := by
  decide +kernel

private theorem small_half (c : Fin 12 → ℤ) (hc : weight c ≤ 3) :
    weight c + weight (transform c) = 0 ∨ 8 ≤ weight c + weight (transform c) := by
  rw [weight_eq_card] at hc
  rw [weight_eq_card, weight_columns]
  have h : (support c).card = 0 ∨ (support c).card = 1 ∨
      (support c).card = 2 ∨ (support c).card = 3 := by omega
  rcases h with h|h|h|h
  · simp [Finset.card_eq_zero.mp h]
  · rw [h]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    simp only [ha, Finset.sum_singleton]
    right
    have := single_weight a
    omega
  · rw [h]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    simp only [he, Finset.sum_insert (by simp [hab] : a ∉ ({b} : Finset _)), Finset.sum_singleton]
    right
    have := pair_weight a b hab
    omega
  · rw [h]
    obtain ⟨a, b, d, hab, had, hbd, he⟩ := Finset.card_eq_three.mp h
    simp only [he, Finset.sum_insert (by simp [hab, had] : a ∉ ({b,d} : Finset _)),
      Finset.sum_insert (by simp [hbd] : b ∉ ({d} : Finset _)), Finset.sum_singleton]
    right
    have := triple_weight a b d hab had hbd
    omega

/-- The only possible total weight below eight is zero. -/
theorem weight_zero_or_ge_eight (c : Fin 12 → ℤ) :
    (∑ i, c i % 2) + (∑ i, (∑ j, A i j * c j) % 2) = 0 ∨
      8 ≤ (∑ i, c i % 2) + (∑ i, (∑ j, A i j * c j) % 2) := by
  change weight c + weight (transform c) = 0 ∨ 8 ≤ weight c + weight (transform c)
  by_cases h : weight c ≤ 3
  · exact small_half c h
  by_cases hh : weight (transform c) ≤ 3
  · simpa only [weight_involution, add_comm (weight (transform c))] using small_half (transform c) hh
  omega

theorem weight_ne_four (c : Fin 12 → ℤ) :
    (∑ i, c i % 2) + (∑ i, (∑ j, A i j * c j) % 2) ≠ 4 := by
  have h := weight_zero_or_ge_eight c
  omega

end SedenionicHopf.PolarizedGolay
