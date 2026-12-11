import SedenionicHopf.LeechWords
import SedenionicHopf.Chapter20LeechLower

/-!
# Integer coordinates of the Leech shell

Work before reflecting coordinate 12. Parity, the Golay check and
one sum congruence characterize the image of the triangular matrix.
The first twelve coefficients fix the first half. The other columns
allow corrections by four, and a final correction by eight.
-/

namespace SedenionicHopf.LeechCoordinates

open PolarizedLeechData PolarizedLeechBasis PolarizedMultiplier
  Chapter20LeechLower LeechWords

noncomputable section

/-- Unreflected real coordinates in units of 1/√8. -/
def coords (r : Fin 24 → ℤ) (i : Fin 24) : ℤ := ∑ j, raw i j * r j

private theorem add (r t : Fin 24 → ℤ) (i : Fin 24) :
    coords (r + t) i = coords r i + coords t i := by
  simp only [coords, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem sum_mod {ι : Type} [Fintype ι] {n : ℤ} {f g : ι → ℤ}
    (h : ∀ j, f j ≡ g j [ZMOD n]) : (∑ j, f j) ≡ (∑ j, g j) [ZMOD n] := by
  rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ => by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact h j

theorem parity (r : Fin 24 → ℤ) (i : Fin 24) : coords r i % 2 = r 0 % 2 := by
  have h : ∀ i j : Fin 24, raw i j ≡ (if j = 0 then 1 else 0) [ZMOD 2] := by
    decide +kernel
  have hp := sum_mod (fun j => (h i j).mul_right (r j))
  simpa [coords, Int.ModEq, ite_mul] using hp

set_option maxHeartbeats 1200000 in
private theorem sums : ∀ j : Fin 24,
    (∑ i, raw i j) ≡ (if j = 0 then 4 else 0) [ZMOD 8] := by
  decide +kernel

theorem total (r : Fin 24 → ℤ) : (∑ i, coords r i) % 8 = (4 * r 0) % 8 := by
  unfold coords
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have ht := sum_mod (fun j => (sums j).mul_right (r j))
  simpa [Int.ModEq, ite_mul] using ht

set_option maxHeartbeats 2000000 in
private theorem second_columns : ∀ (i : Fin 12) (j : Fin 24),
    raw (i.natAdd 12) j ≡
      (∑ k : Fin 12, A i k * raw (k.castAdd 12) j) + (if j = 0 then 2 else 0) [ZMOD 4] := by
  decide +kernel

private theorem second (r : Fin 24 → ℤ) (i : Fin 12) :
    coords r (i.natAdd 12) % 4 =
      ((∑ k : Fin 12, A i k * coords r (k.castAdd 12)) + 2 * r 0) % 4 := by
  have he : (∑ k : Fin 12, A i k * coords r (k.castAdd 12)) =
      ∑ j : Fin 24, (∑ k : Fin 12, A i k * raw (k.castAdd 12) j) * r j := by
    simp only [coords, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [he]
  have h := sum_mod (fun j => (second_columns i j).mul_right (r j))
  simpa [Int.ModEq, add_mul, ite_mul, Finset.sum_add_distrib] using h

private theorem first (r : Fin 24 → ℤ) (i : Fin 12) :
    coords r (i.castAdd 12) = r 0 + (if i = 0 then 0 else 2) * r (i.castAdd 12) := by
  have h : ∀ (i : Fin 12) (j : Fin 24), raw (i.castAdd 12) j =
      (if j = 0 then 1 else 0) + (if j = i.castAdd 12 then (if i = 0 then 0 else 2) else 0)
      := by decide +kernel
  simp only [coords, h, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem tail (t : Fin 24 → ℤ) (ht : ∀ i, i.val < 12 → t i = 0)
    (i : Fin 24) (hi : i ≠ 23) : coords t i = 4 * t i := by
  rw [coords, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases h : i.val < 12
    · simp [ht i h]
    have h0 : i ≠ 0 := by omega
    simp [raw, h0, h, hi]
  · intro j _ hji
    by_cases h : j.val < 12
    · simp [ht j h]
    have h0 : j ≠ 0 := by omega
    simp [raw, h0, h, hi, Ne.symm hji]

private theorem last (a : ℤ) (i : Fin 24) :
    coords (Pi.single 23 a) i = if i = 23 then 8 * a else 0 := by
  have h : raw i 23 = if i = 23 then 8 else 0 := by
    have hh : ∀ j : Fin 24, raw j 23 = if j = 23 then 8 else 0 := by decide +kernel
    exact hh i
  simp [coords, Pi.single_apply, h, mul_ite, ite_mul]

private theorem row_sum : ∀ i : Fin 12, (∑ j, A i j) ≡ 3 [ZMOD 4] := by
  decide +kernel

theorem check (r : Fin 24 → ℤ) {p : ℤ} (hp : r 0 % 2 = p) :
    code (bits p (coords r)) := by
  refine ⟨fun i => by unfold bits; omega, fun i => ?_⟩
  let c := bits p (coords r)
  have hu (k : Fin 24) : coords r k ≡ p + 2 * c k [ZMOD 4] := by
    have he := parity r k
    rw [Int.ModEq]
    unfold c bits
    omega
  have hs := sum_mod (fun j : Fin 12 => (hu (j.castAdd 12)).mul_left (A i j))
  have he : (∑ j : Fin 12, A i j * (p + 2 * c (j.castAdd 12))) =
      (∑ j, A i j) * p + 2 * ∑ j : Fin 12, A i j * c (j.castAdd 12) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_left_comm (A i _) 2]
  rw [he] at hs
  have hrow := (row_sum i).mul_right p
  have h := second r i
  have hv := hu (i.natAdd 12)
  rw [Int.ModEq] at hs hrow hv
  change c (i.natAdd 12) % 2 = (∑ j : Fin 12, A i j * c (j.castAdd 12)) % 2
  omega

private theorem scale (r : Fin 24 → ℤ) :
    8 * ‖point basis r‖ ^ 2 = ((∑ i, coords r i ^ 2 : ℤ) : ℝ) := by
  have hs (i : Fin 24) : coord r i ^ 2 = coords r i ^ 2 := by
    unfold coord coords mat
    by_cases h : i = 12 <;> simp [h, Finset.sum_neg_distrib]
  rw [coe_basis, PolarizedLeechGram.scaled_norm]
  simp_rw [hs]

theorem mem_iff (r : Fin 24 → ℤ) : r ∈ shell ↔ (∑ i, coords r i ^ 2) = 32 := by
  rw [mem_shell]
  have h : ‖point basis r‖ ^ 2 = 4 ↔ ((∑ i, coords r i ^ 2 : ℤ) : ℝ) = 32 := by
    constructor <;> intro <;> linarith [scale r]
  exact h.trans (by norm_cast)

theorem injective : Function.Injective coords := by
  intro r t he
  have hz : coords (r - t) = 0 := by
    funext i
    have h := congrFun he i
    simp only [coords, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr h
  have hq := scale (r - t)
  rw [hz] at hq
  simp at hq
  exact sub_eq_zero.mp ((PolarizedSpan.point_eq_zero basis _).mp hq)

theorem valid_coords {r : Fin 24 → ℤ} (hr : r ∈ shell) :
    valid (r 0 % 2) (coords r) := by
  refine ⟨parity r, check r rfl, ?_, (mem_iff r).mp hr⟩
  rw [total]
  omega

private theorem agree {v w : Fin 24 → ℤ} {p : ℤ}
    (hv : ∀ i, v i % 2 = p) (hw : ∀ i, w i % 2 = p)
    (cv : code (bits p v)) (cw : code (bits p w))
    (he : ∀ i : Fin 12, v (i.castAdd 12) = w (i.castAdd 12)) (i : Fin 24) :
    (v i - w i) % 4 = 0 := by
  have hc : bits p v i % 2 = bits p w i % 2 := by
    induction i using Fin.addCases (m := 12) (n := 12) with
    | left j => simp only [bits, he]
    | right j => rw [cv.2 j, cw.2 j]; simp only [bits, he]
  have := hv i
  have := hw i
  unfold bits at hc
  omega

private theorem first_lift {v : Fin 24 → ℤ} {p : ℤ}
    (hv : ∀ i, v i % 2 = p) (hc : code (bits p v)) :
    ∃ r : Fin 24 → ℤ, r 0 % 2 = p ∧ (∀ i : Fin 12, coords r (i.castAdd 12) = v (i.castAdd 12)) ∧
      ∀ i, (v i - coords r i) % 4 = 0 := by
  let r : Fin 24 → ℤ := fun i => if i = 0 then v 0 else (v i - v 0) / 2
  have h0 : r 0 = v 0 := by simp [r]
  have hp : r 0 % 2 = p := by rw [h0, hv]
  have hl (i : Fin 12) : coords r (i.castAdd 12) = v (i.castAdd 12) := by
    rw [first, h0]
    by_cases hi : i = 0
    · rw [if_pos hi, zero_mul, add_zero, hi]
      rfl
    have hi' : i.castAdd 12 ≠ 0 := fun h => hi (Fin.ext (congrArg (@Fin.val 24) h))
    have := hv (i.castAdd 12)
    have := hv 0
    rw [if_neg hi, show r (i.castAdd 12) = _ from if_neg hi']
    omega
  exact ⟨r,hp,hl,agree hv (fun i => (parity r i).trans hp) hc (check r hp)
    (fun i => (hl i).symm)⟩

private theorem last_lift {v r : Fin 24 → ℤ}
    (he : ∀ i, i ≠ 23 → coords r i = v i)
    (hs : (∑ i, v i) % 8 = (∑ i, coords r i) % 8) :
    ∃ u, coords u = v := by
  have h : (∑ i, v i) - ∑ i, coords r i = v 23 - coords r 23 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single_of_mem 23 (Finset.mem_univ 23)
      (fun i _ hi => by rw [he i hi, sub_self])
  let a := (v 23 - coords r 23) / 8
  refine ⟨r + Pi.single 23 a, ?_⟩
  funext i
  rw [add, last]
  split_ifs with hi
  · rw [hi]
    unfold a
    omega
  · rw [he i hi, add_zero]

/-- Lift every valid vector to integral coefficients in the original basis. -/
theorem lift {v : Fin 24 → ℤ} {p : ℤ} (hv : valid p v) :
    ∃ r ∈ shell, coords r = v := by
  obtain ⟨r,hp,hl,hm⟩ := first_lift hv.1 hv.2.1
  let t : Fin 24 → ℤ := fun i => (v i - coords r i) / 4
  have ht (i : Fin 24) (hi : i.val < 12) : t i = 0 := by
    have h : coords r i = v i := hl ⟨i.val,hi⟩
    simp [t, h]
  have he (i : Fin 24) (hi : i ≠ 23) : coords (r+t) i = v i := by
    rw [add, tail t ht i hi]
    have := hm i
    unfold t
    omega
  have hs : (∑ i, v i) % 8 = (∑ i, coords (r+t) i) % 8 := by
    rw [hv.2.2.1, total, Pi.add_apply, ht 0 (by decide), add_zero]
    omega
  obtain ⟨u,hu⟩ := last_lift he hs
  exact ⟨u,(mem_iff u).mpr (by rw [hu]; exact hv.2.2.2),hu⟩

/-- The map from lattice coefficients to unscaled coordinates gives
a bijection on shortest shells. -/
theorem card_eq (s : Finset (Fin 24 → ℤ)) (hs : ∀ v, v ∈ s ↔ valid 0 v ∨ valid 1 v) :
    Chapter20LeechLower.shell.card = s.card := by
  refine Finset.card_bij (fun r _ => coords r) ?_ (fun _ _ _ _ h => injective h) ?_
  · intro r hr
    have h := valid_coords hr
    apply (hs _).mpr
    rcases (show r 0 % 2 = 0 ∨ r 0 % 2 = 1 by omega) with hp|hp
    · left; rwa [hp] at h
    · right; rwa [hp] at h
  · intro v hv
    rcases (hs v).mp hv with h|h <;> obtain ⟨r,hr,he⟩ := lift h <;> exact ⟨r,hr,he⟩

end
end SedenionicHopf.LeechCoordinates
