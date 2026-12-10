import SedenionicHopf.PolarizedGolay
import SedenionicHopf.PolarizedLeechData
import SedenionicHopf.PolarizedMultiplier

/-!
# Excluding roots from the 24-dimensional example

The unscaled squared length is a multiple of 16. To exclude 16, first
use parity. The even coordinates can be halved, yielding a word of
squared length four. The coordinate sum condition rules out one entry
of magnitude two. Four entries of magnitude one would give a binary
codeword of weight four.
-/

namespace SedenionicHopf.PolarizedLeechMinimum

open PolarizedMultiplier PolarizedLeechData

noncomputable section

private def X (r : Fin 24 → ℤ) (i : Fin 24) := ∑ j, raw i j * r j

private theorem square (r : Fin 24 → ℤ) (i : Fin 24) : coord r i ^ 2 = X r i ^ 2 := by
  unfold coord X mat
  by_cases h : i = 12 <;> simp [h, Finset.sum_neg_distrib]

private theorem parity (r : Fin 24 → ℤ) (i : Fin 24) : X r i % 2 = r 0 % 2 := by
  have h : ∀ i j : Fin 24, raw i j % 2 = if j = 0 then 1 else 0 := by decide +kernel
  have hd : (2 : ℤ) ∣ X r i - ∑ j : Fin 24, (if j = 0 then (1 : ℤ) else 0) * r j := by
    rw [X, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, h]
    split <;> decide
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  simpa using hd

private def half (i j : Fin 24) := if j = 0 then raw i j else raw i j / 2

private def Y (s : Fin 24 → ℤ) (i : Fin 24) := ∑ j, half i j * s j

private theorem halve {r : Fin 24 → ℤ} (hp : r 0 % 2 = 0) :
    ∃ s, ∀ i, X r i = 2 * Y s i := by
  have h : ∀ i j : Fin 24, j ≠ 0 → 2 * half i j = raw i j := by decide +kernel
  refine ⟨fun j => if j = 0 then r j / 2 else r j, fun i => ?_⟩
  rw [X, Y, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp only [if_true, half, mul_left_comm 2 (raw i 0),
      Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hp)]
  · rw [if_neg hj, ← mul_assoc, h i j hj]

private def add12 (f : Fin 12 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
  f 6 + f 7 + f 8 + f 9 + f 10 + f 11

private theorem add12_eq (f : Fin 12 → ℤ) : add12 f = ∑ i, f i := by
  simp [add12, Fin.sum_univ_succ, add_assoc]

private def add24 (f : Fin 24 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
  f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
  f 12 + f 13 + f 14 + f 15 + f 16 + f 17 +
  f 18 + f 19 + f 20 + f 21 + f 22 + f 23

private theorem add24_eq (f : Fin 24 → ℤ) : add24 f = ∑ i, f i := by
  simp [add24, Fin.sum_univ_succ, add_assoc]

private theorem sum_condition (s : Fin 24 → ℤ) : 4 ∣ ∑ i, Y s i := by
  have h : ∀ j : Fin 24, add24 (fun i => half i j) % 4 = 0 := by decide +kernel
  unfold Y
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro j _
  rw [← Finset.sum_mul]
  apply dvd_mul_of_dvd_left
  rw [Int.dvd_iff_emod_eq_zero, ← add24_eq]
  exact h j

set_option maxHeartbeats 1600000 in
private theorem code_coordinate (s : Fin 24 → ℤ) (i : Fin 12) :
    Y s (i.natAdd 12) % 2 = (∑ k : Fin 12, A i k * Y s (k.castAdd 12)) % 2 := by
  have h : ∀ (i : Fin 12) (j : Fin 24), half (i.natAdd 12) j % 2 =
      add12 (fun k => A i k * half (k.castAdd 12) j) % 2 := by decide +kernel
  have he : (∑ k : Fin 12, A i k * Y s (k.castAdd 12)) =
      ∑ j : Fin 24, (∑ k : Fin 12, A i k * half (k.castAdd 12) j) * s j := by
    simp only [Y, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [he, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    Y, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← add12_eq]
  exact h i j

private theorem small_coordinates {y : Fin 24 → ℤ} (hs : 4 ∣ ∑ i, y i)
    (ht : ∑ i, y i ^ 2 = 4) (i : Fin 24) : y i ^ 2 = y i % 2 := by
  have hn (j : Fin 24) (_ : j ∈ Finset.univ) : 0 ≤ y j ^ 2 := sq_nonneg _
  have hi := (Finset.single_le_sum hn (Finset.mem_univ i)).trans_eq ht
  have hl : -2 ≤ y i := by nlinarith
  have hu : y i ≤ 2 := by nlinarith
  by_cases h : y i ^ 2 = 4
  · have hsum := Finset.add_sum_erase Finset.univ (fun j => y j ^ 2) (Finset.mem_univ i)
    dsimp only at hsum
    have hz : ∑ j ∈ Finset.univ.erase i, y j ^ 2 = 0 := by linarith
    have he : ∑ j, y j = y i := by
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j hj hji => ?_
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp hz j (Finset.mem_erase.mpr ⟨hji, hj⟩))
    rw [he] at hs
    have hy : y i = 0 := by omega
    simp [hy]
  · interval_cases y i <;> norm_num at *

theorem length_ne_sixteen (r : Fin 24 → ℤ) :
    ∑ i, coord r i ^ 2 ≠ 16 := by
  simp_rw [square]
  intro he
  have hp : r 0 % 2 = 0 := by
    by_contra hn
    have hm (i : Fin 24) : (1 : ℤ) ≤ X r i ^ 2 := by
      have hne : X r i ≠ 0 := by intro h; apply hn; rw [← parity r i, h]; decide
      have hh := sq_pos_of_ne_zero hne
      omega
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
    rw [he] at ha
    norm_num at ha
  obtain ⟨s, hs⟩ := halve hp
  have ht : ∑ i, Y s i ^ 2 = 4 := by
    simp only [hs, mul_pow, ← Finset.mul_sum] at he
    omega
  apply PolarizedGolay.weight_ne_four (fun i => Y s (i.castAdd 12))
  have h : (∑ i, Y s i % 2) = 4 := by
    simp_rw [← small_coordinates (sum_condition s) ht, ht]
  rw [Fin.sum_univ_add (a := 12) (b := 12)] at h
  simp_rw [code_coordinate] at h
  exact h

end
end SedenionicHopf.PolarizedLeechMinimum
