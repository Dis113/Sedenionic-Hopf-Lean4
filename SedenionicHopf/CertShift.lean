import SedenionicHopf.CertNodes
import SedenionicHopf.CertShiftCore

/-!
# Clearing denominators and checking the signs in Lemma 20.21

Horner expansion at the rational node keeps the coefficient lists
integral. The simple factor is removed by a forward recurrence. The
quotient is certified by multiplying it back before using its signs.
-/

namespace SedenionicHopf.CertShift

open Polynomial CertPoly CertNodes RationalNodes

export CertShiftCore (shift length_shift allPositive quotient length_quotient)

private theorem scale : C A + C B * X = C B * (C (A/B) + X) := by
  have hb : B ≠ 0 := by norm_num [B]
  rw [mul_add,← map_mul,mul_div_cancel₀ _ hb]

theorem poly_shift (l : List ℤ) :
    poly (shift l) = C (B ^ (l.length - 1)) * (poly l).comp (C (A/B) + X) := by
  induction l with
  | nil => simp [shift,poly]
  | cons c l ih =>
    rw [shift,poly_add,poly_lin,ih,cast_a,cast_b]
    cases l with
    | nil => simp [poly]
    | cons d t =>
      rw [scale]
      simp only [List.length_cons,Nat.add_sub_cancel,poly,add_comp,mul_comp,
        C_comp,X_comp,Int.cast_mul,Int.cast_pow,cast_b,map_mul,mul_zero,add_zero]
      rw [pow_succ,map_mul]
      ring

theorem coeff_pos {l : List ℤ} {j : ℕ} (hp : allPositive l = true)
    (hj : j < l.length) : 0 < (poly l).coeff j := by
  rw [coeff_poly,List.getD_eq_getElem _ _ hj]
  exact Int.cast_pos.mpr (of_decide_eq_true (List.all_eq_true.mp hp _ (List.getElem_mem hj)))

theorem shifted_pos {l : List ℤ} (hl : l.length = 85)
    (hp : allPositive (shift l) = true) :
    ∀ j ≤ 84, 0 < ((poly l).comp (C (A/B) + X)).coeff j := by
  intro j hj
  have h := coeff_pos hp (show j < (shift l).length by rw [length_shift,hl]; omega)
  rw [poly_shift,coeff_C_mul] at h
  exact (mul_pos_iff_of_pos_left (pow_pos (by norm_num [B] : 0 < B) _)).mp h

theorem division {l : List ℤ} (he : l = lin a (-b) (quotient l)) :
    poly l = RationalNodes.linear * poly (quotient l) := by
  have h := congrArg poly he
  rw [poly_lin,cast_a,Int.cast_neg,cast_b,map_neg,neg_mul,← sub_eq_add_neg] at h
  exact h

end SedenionicHopf.CertShift
