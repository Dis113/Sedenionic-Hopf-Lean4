import SedenionicHopf.LeechWords
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Even coordinates of the shortest Leech vectors

At squared sum 32, the codeword obtained by halving has weight zero
or eight. The first case allows two entries of magnitude four with
arbitrary signs. In the second case the support is fixed by the word
and the sum condition requires an even number of negative signs.
-/

namespace SedenionicHopf.LeechEven

open LeechWords

noncomputable section

variable {s t : Finset (Fin 24)} {m : ℤ} {c v : Fin 24 → ℤ}

private def signed (m : ℤ) (s t : Finset (Fin 24)) (i : Fin 24) : ℤ :=
  (if i ∈ s then m else 0) - (if i ∈ t then 2 * m else 0)

private theorem signed_injective (s : Finset (Fin 24)) (hm : 0 < m) :
    Function.Injective (signed m s) := by
  intro t u h
  ext i
  have hi := congrFun h i
  unfold signed at hi
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp [ht,hu] at hi ⊢ <;> omega

private theorem total (m : ℤ) (s t : Finset (Fin 24)) :
    (∑ i, signed m s t i) = (s.card : ℤ) * m - (t.card : ℤ) * (2 * m) := by
  simp [signed, Finset.sum_sub_distrib, Finset.sum_ite_mem]

private def signs (m : ℤ) (s : Finset (Fin 24)) : Finset (Fin 24 → ℤ) :=
  (s.powerset.filter fun t => ((s.card : ℤ) * m - (t.card : ℤ) * (2 * m)) % 8 = 0).image
    (signed m s)

private theorem mem_signs (hm : 0 < m) :
    v ∈ signs m s ↔
      (∀ i, v i ^ 2 = if i ∈ s then m ^ 2 else 0) ∧ (∑ i, v i) % 8 = 0 := by
  simp only [signs, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨t,⟨ht,h⟩,rfl⟩
    refine ⟨fun i => ?_, by rwa [total]⟩
    by_cases hit : i ∈ t
    · simp only [signed, if_pos hit, if_pos (ht hit)]
      ring
    · by_cases his : i ∈ s <;> simp [signed, hit, his]
  rintro ⟨hv,h⟩
  let t := s.filter fun i => v i < 0
  have he : signed m s t = v := by
    funext i
    have hi := hv i
    by_cases his : i ∈ s
    · rw [if_pos his, sq_eq_sq_iff_eq_or_eq_neg] at hi
      simp only [signed, if_pos his, t, Finset.mem_filter, his, if_true, true_and]
      split <;> omega
    · rw [if_neg his, sq_eq_zero_iff] at hi
      simp [signed, t, his, hi]
  refine ⟨t,⟨Finset.filter_subset _ _,?_⟩,he⟩
  rwa [← total, he]

private theorem card_signs (s : Finset (Fin 24)) (hm : 0 < m) :
    (signs m s).card =
      ∑ j ∈ Finset.range (s.card + 1), s.card.choose j •
        (if ((s.card : ℤ) * m - (j : ℤ) * (2 * m)) % 8 = 0 then 1 else 0 : ℕ) := by
  rw [signs, Finset.card_image_of_injective _ (signed_injective s hm), Finset.card_filter]
  exact Finset.sum_powerset_apply_card (fun j : ℕ =>
    (if ((s.card : ℤ) * m - (j : ℤ) * (2 * m)) % 8 = 0 then 1 else 0 : ℕ))

private theorem sum_sq {z : ℤ} (h : ∀ i, v i ^ 2 = if i ∈ s then z else 0) :
    (∑ i, v i ^ 2) = (s.card : ℤ) * z := by
  simp [h, Finset.sum_ite_mem]

private def support (v : Fin 24 → ℤ) : Finset (Fin 24) :=
  Finset.univ.filter fun i => v i ≠ 0

private theorem support_code (hc : code c) : ((support c).card : ℤ) = ∑ i, c i := by
  rw [support, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc.1 i
  split <;> omega

private def pairs : Finset (Fin 24 → ℤ) :=
  (Finset.univ.powersetCard 2).biUnion (signs 4)

private theorem mem_pairs :
    v ∈ pairs ↔
      ∃ s : Finset (Fin 24), s.card = 2 ∧
        (∀ i, v i ^ 2 = if i ∈ s then 4 ^ 2 else 0) ∧ (∑ i, v i) % 8 = 0 := by
  simp [pairs, Finset.mem_powersetCard, mem_signs (by decide : (0 : ℤ) < 4)]

private theorem card_pairs : pairs.card = 1104 := by
  have hd {v : Fin 24 → ℤ} (s : Finset (Fin 24)) (hv : v ∈ signs 4 s) : support v = s := by
    ext i
    have hi := ((mem_signs (by decide : (0 : ℤ) < 4)).mp hv).1 i
    by_cases his : i ∈ s
    · rw [if_pos his, sq_eq_sq_iff_eq_or_eq_neg] at hi
      simp [support, his]
      omega
    · rw [if_neg his, sq_eq_zero_iff] at hi
      simp [support, his, hi]
  have hcard (s : Finset (Fin 24)) (hs : s ∈ Finset.univ.powersetCard 2) :
      (signs 4 s).card = 4 := by
    rw [card_signs _ (by decide), (Finset.mem_powersetCard.mp hs).2]
    decide +kernel
  rw [pairs, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide +kernel
  · intro s _ t _ hne
    refine Finset.disjoint_left.mpr fun v hs ht => ?_
    exact hne ((hd s hs).symm.trans (hd t ht))

private theorem coordinate (hv : valid 0 v) (i : Fin 24) :
    v i = 0 ∨ v i = 2 ∨ v i = -2 ∨ v i = 4 ∨ v i = -4 := by
  have hb : v i ^ 2 ≤ 32 :=
    (Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans_eq hv.2.2.2
  have hl : -6 < v i := by by_contra! h; nlinarith
  have hu : v i < 6 := by by_contra! h; nlinarith
  have he := hv.1 i
  omega

private theorem bit_le_square (hv : valid 0 v) (hb : bits 0 v = c)
    (i : Fin 24) (_ : i ∈ Finset.univ) : 4 * c i ≤ v i ^ 2 := by
  rw [← hb, bits]
  rcases coordinate hv i with hi|hi|hi|hi|hi <;> norm_num [hi]

private theorem pair_iff (hc : code c) (h0 : (∑ i, c i) = 0) :
    v ∈ pairs ↔ valid 0 v ∧ bits 0 v = c := by
  have hc0 : ∀ i, c i = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hc.1 j).1)).mp h0 i
      (Finset.mem_univ i)
  rw [mem_pairs]
  constructor
  · rintro ⟨s,hs,hv,h⟩
    have hv' (i : Fin 24) : v i = 0 ∨ v i = 4 ∨ v i = -4 := by
      have hi := hv i
      split at hi
      · exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hi)
      · exact Or.inl (sq_eq_zero_iff.mp hi)
    have hb : bits 0 v = c := by
      funext i
      rw [hc0, bits]
      have := hv' i
      omega
    refine ⟨⟨fun i => by have := hv' i; omega, hb.symm ▸ hc, h, ?_⟩,hb⟩
    rw [sum_sq hv, hs]
    decide
  rintro ⟨hv,hb⟩
  have he (i : Fin 24) : v i ^ 2 = if i ∈ support v then 4 ^ 2 else 0 := by
    have hi := congrFun hb i
    rw [hc0, bits] at hi
    have hi' := coordinate hv i
    have h : v i = 0 ∨ v i = 4 ∨ v i = -4 := by omega
    rcases h with h|h|h <;> norm_num [support,h]
  refine ⟨support v,?_,he,hv.2.2.1⟩
  have hs := (sum_sq he).symm.trans hv.2.2.2
  norm_num at hs
  omega

private theorem octad_iff (hc : code c) (h8 : (∑ i, c i) = 8) :
    v ∈ signs 2 (support c) ↔ valid 0 v ∧ bits 0 v = c := by
  have hw : (support c).card = 8 := by exact_mod_cast (support_code hc).trans h8
  rw [mem_signs (by decide)]
  constructor
  · rintro ⟨hv,h⟩
    have hcoordinate (i : Fin 24) : v i % 2 = 0 ∧ bits 0 v i = c i := by
      have hi := hv i
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := hc.1 i
      rw [bits]
      split at hi
      · rw [sq_eq_sq_iff_eq_or_eq_neg] at hi
        omega
      · rw [sq_eq_zero_iff] at hi
        omega
    have hb : bits 0 v = c := funext fun i => (hcoordinate i).2
    refine ⟨⟨fun i => (hcoordinate i).1, hb.symm ▸ hc,h,?_⟩,hb⟩
    rw [sum_sq hv,hw]
    decide
  rintro ⟨hv,hb⟩
  have hs : ∑ i, 4 * c i = ∑ i, v i ^ 2 := by
    rw [← Finset.mul_sum, h8, hv.2.2.2]
    decide
  refine ⟨fun i => ?_, hv.2.2.1⟩
  have hi := (Finset.sum_eq_sum_iff_of_le (bit_le_square hv hb)).mp hs i (Finset.mem_univ _)
  have := hc.1 i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hi]
  split <;> norm_num <;> omega

private theorem weight_le (hv : valid 0 v) (hb : bits 0 v = c) : (∑ i, c i) ≤ 8 := by
  have h := Finset.sum_le_sum (bit_le_square hv hb)
  rw [← Finset.mul_sum, hv.2.2.2] at h
  omega

/-- Even vectors with a prescribed binary word after halving. -/
def fiber (c : Fin 24 → ℤ) : Finset (Fin 24 → ℤ) :=
  if (∑ i, c i) = 0 then pairs else
  if (∑ i, c i) = 8 then signs 2 (support c) else ∅

theorem mem_fiber (hc : code c) (v : Fin 24 → ℤ) :
    v ∈ fiber c ↔ valid 0 v ∧ bits 0 v = c := by
  rw [fiber]
  split_ifs with h0 h8
  · exact pair_iff hc h0
  · exact octad_iff hc h8
  simp only [Finset.not_mem_empty, false_iff]
  rintro ⟨hv,hb⟩
  exact h8 (le_antisymm (weight_le hv hb) ((weight_gap hc).resolve_left h0))

theorem card_fiber (hc : code c) :
    (fiber c).card = (if (∑ i, c i) = 0 then 1104 else 0) +
      (if (∑ i, c i) = 8 then 128 else 0) := by
  rw [fiber]
  split_ifs with h0 h8 h8
  · omega
  · exact card_pairs
  · have hw : (support c).card = 8 := by exact_mod_cast (support_code hc).trans h8
    rw [card_signs _ (by decide), hw]
    decide +kernel
  · rfl

end
end SedenionicHopf.LeechEven
