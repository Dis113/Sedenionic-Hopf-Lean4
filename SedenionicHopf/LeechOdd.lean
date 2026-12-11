import SedenionicHopf.LeechWords

/-!
# Odd shortest vectors of the Leech lattice

A vector with 24 odd coordinates and squared sum 32 has precisely one
coordinate of magnitude three. Its position and the codeword formed by
the second binary digits determine all signs. The weight divisibility
of the code gives the sum congruence for every one of the 24 choices.
-/

namespace SedenionicHopf.LeechOdd

open LeechWords

private def entry (c : Fin 24 → ℤ) (k i : Fin 24) : ℤ :=
  1 - 2 * c i - if k = i then 4 * (1 - 2 * c k) else 0

private theorem digit {c : Fin 24 → ℤ} (hc : code c) (k : Fin 24) :
    bits 1 (entry c k) = c := by
  funext i
  have := hc.1 i
  unfold bits entry
  split <;> omega

private theorem square {c : Fin 24 → ℤ} (hc : code c) (k i : Fin 24) :
    entry c k i ^ 2 = 1 + if k = i then 8 else 0 := by
  obtain ⟨hl,hu⟩ := hc.1 i
  unfold entry
  by_cases h : k = i
  · subst k
    interval_cases c i <;> norm_num [entry]
  · interval_cases c i <;> norm_num [entry,h]

private theorem admissible {c : Fin 24 → ℤ} (hc : code c) (k : Fin 24) :
    valid 1 (entry c k) := by
  refine ⟨fun i => ?_, by rw [digit hc]; exact hc, ?_, ?_⟩
  · unfold entry
    split <;> omega
  · simp only [entry, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have := weight_dvd hc
    omega
  · simp only [square hc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

private theorem unique_large {v : Fin 24 → ℤ} (hv : valid 1 v) :
    ∃ k : Fin 24, ∀ i, v i ^ 2 = 1 + if k = i then 8 else 0 := by
  have hpos (i : Fin 24) : 0 ≤ v i ^ 2 - 1 := by
    have hn : v i ≠ 0 := by have := hv.1 i; omega
    have := sq_pos_of_ne_zero hn
    omega
  have ht : ∑ i, (v i ^ 2 - 1) = 8 := by
    rw [Finset.sum_sub_distrib, hv.2.2.2]
    norm_num
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, (v i ^ 2 - 1) ≠ 0 by
    rw [ht]; decide)
  have hk' : 8 ≤ v k ^ 2 - 1 := by
    have hp := hv.1 k
    have hn : v k ≠ -1 := fun h => hk (by simp [h])
    have hn' : v k ≠ 1 := fun h => hk (by simp [h])
    rcases (show v k ≤ -3 ∨ 3 ≤ v k by omega) with h|h <;> nlinarith
  have he := Finset.add_sum_erase Finset.univ (fun i => v i ^ 2 - 1) (Finset.mem_univ k)
  dsimp only at he
  rw [ht] at he
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k, (v i ^ 2 - 1) :=
    Finset.sum_nonneg fun i _ => hpos i
  have hz : ∑ i ∈ Finset.univ.erase k, (v i ^ 2 - 1) = 0 := by omega
  refine ⟨k,fun i => ?_⟩
  by_cases h : k = i
  · rw [if_pos h, ← h]
    omega
  rw [if_neg h]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp hz i
    (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩)
  omega

private theorem recover {v : Fin 24 → ℤ} (hv : valid 1 v) :
    ∃ k, entry (bits 1 v) k = v := by
  obtain ⟨k,hk⟩ := unique_large hv
  refine ⟨k,?_⟩
  funext i
  have he := hk i
  have hp := hv.1 i
  unfold entry bits
  by_cases h : k = i
  · subst k
    rw [if_pos rfl] at he ⊢
    have := mul_eq_zero.mp (show (v i - 3) * (v i + 3) = 0 by nlinarith)
    omega
  rw [if_neg h] at he ⊢
  have := mul_eq_zero.mp (show (v i - 1) * (v i + 1) = 0 by nlinarith)
  omega

/-- All odd vectors in the unscaled shortest shell. -/
def vectors : Finset (Fin 24 → ℤ) :=
  (words ×ˢ (Finset.univ : Finset (Fin 24))).image (fun p => entry p.1 p.2)

theorem mem_vectors (v : Fin 24 → ℤ) : v ∈ vectors ↔ valid 1 v := by
  simp only [vectors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, mem_words]
  constructor
  · rintro ⟨⟨c,k⟩,h,rfl⟩
    exact admissible h k
  intro hv
  obtain ⟨k,hk⟩ := recover hv
  exact ⟨(bits 1 v,k),hv.2.1,hk⟩

private theorem distinct {c d : Fin 24 → ℤ} {k l : Fin 24} (hc : code c) (hd : code d)
    (he : entry c k = entry d l) : (c,k) = (d,l) := by
  have hcd : c = d := by rw [← digit hc k, he, digit hd]
  have hkl : k = l := by
    have hs := square hc k k
    rw [he, square hd, if_pos rfl] at hs
    by_contra hn
    rw [if_neg (Ne.symm hn)] at hs
    norm_num at hs
  exact Prod.ext hcd hkl

private theorem count (W : Finset (Fin 24 → ℤ)) (hw : ∀ c ∈ W, code c) :
    ((W ×ˢ (Finset.univ : Finset (Fin 24))).image (fun p => entry p.1 p.2)).card =
      W.card * 24 := by
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  intro a ha b hb he
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at ha hb
  exact distinct (hw _ ha) (hw _ hb) he

theorem card_vectors : vectors.card = 98304 := by
  have h := count words (fun c hc => (mem_words c).mp hc)
  rw [card_words] at h
  exact h

end SedenionicHopf.LeechOdd
