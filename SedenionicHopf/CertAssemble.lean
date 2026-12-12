import SedenionicHopf.CertOrigin
import SedenionicHopf.CertShift
import SedenionicHopf.CertParity
import SedenionicHopf.Chapter20Rational

/-!
# From integer checks to the finite polynomial witness

Check the parities before scaling. Scalar multiplication commutes with
the Laguerre coefficient transform, so a single common pair of scales
can then be used for the division, positivity and origin identities.
-/

namespace SedenionicHopf.CertAssemble

open Polynomial CertPoly CertNodes CertShift RationalDigits

private theorem scaled {l : List ℤ} {i : ℕ}
    (h : LaguerreParity.coeff 168 (poly (product l)).coeff i = 0) (z : ℤ) :
    LaguerreParity.coeff 168 (RationalNodes.R * (C (z:ℝ) * poly l)).coeff i = 0 := by
  rw [mul_left_comm,← poly_product]
  refine Eq.trans ?_ (mul_eq_zero_of_right (z:ℝ) h)
  simp only [LaguerreParity.coeff,coeff_C_mul]
  rw [mul_left_comm (z:ℝ)]
  apply congrArg ((-1:ℝ)^i * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem deg {l : List ℤ} (hl : l.length ≤ 85) (z : ℤ) :
    (RationalNodes.R * (C (z:ℝ) * poly l)).natDegree < 168 := by
  rw [← poly_scale,← poly_product]
  have he : (product (l.map (z * ·))).length = l.length + 83 := by
    rw [length_product,List.length_map]
  have hn : product (l.map (z * ·)) ≠ [] :=
    List.length_pos_iff.mp (by omega)
  exact (CertPoly.degree hn).trans_le (by omega)

theorem witness {s t g d h : List ℤ} {u v : ℤ}
    (hs : s.length = 84) (ht : t.length = 85)
    (hos : CertParity.check (product s) 1 0 84 = true)
    (het : CertParity.check (product t) 0 0 84 = true)
    (hg : CertPoly.add (s.map (u * ·)) (t.map (v * ·)) = g)
    (hd : CertPoly.add (s.map (u * ·)) (t.map ((-v) * ·)) = d)
    (hdiv : d = lin a (-b) h)
    (hg0 : 0 < g.getD 0 0)
    (hgs : allPositive (shift g) = true)
    (hh : allPositive h = true)
    (hc : g.getD 0 0 * (den:ℤ) = (4 * b * h.getD 0 0) * (num:ℤ)) :
    Chapter20Rational.Witness := by
  let S := C (u:ℝ) * poly s
  let T := C (v:ℝ) * poly t
  have he : S + T = poly g := by
    rw [← hg,poly_add,poly_scale,poly_scale]
  have hf : S - T = poly d := by
    rw [← hd,poly_add,poly_scale,poly_scale,Int.cast_neg,map_neg,neg_mul,sub_eq_add_neg]
  have hgl : g.length = 85 := by
    rw [← hg,length_add,List.length_map,List.length_map,hs,ht]
    rfl
  have hhl : h.length = 84 := by
    have hdl : d.length = 85 := by
      rw [← hd,length_add,List.length_map,List.length_map,hs,ht]
      rfl
    rw [hdiv,length_lin] at hdl
    omega
  have hgdeg := CertPoly.degree (List.length_pos_iff.mp (by omega : 0 < g.length))
  have hhdeg := CertPoly.degree (List.length_pos_iff.mp (by omega : 0 < h.length))
  have ho := CertParity.odd (by rw [length_product,hs]; decide) hos
  have hev := CertParity.even (by rw [length_product,ht]) het
  refine ⟨S,T,poly h,?_,?_⟩
  · unfold RationalNodes.Conditions
    rw [he,hf,hdiv,poly_linear]
    exact ⟨rfl,deg (show s.length ≤ 85 by omega) u,deg ht.le v,
      fun i hi hp => scaled (ho i hi hp) u,fun i hi hp => scaled (hev i hi hp) v,
      by omega, by omega,CertOrigin.origin hg0,shifted_pos hgl hgs,
      fun j hj => coeff_pos hh (by omega)⟩
  · rw [he]
    exact CertOrigin.cross hc

end SedenionicHopf.CertAssemble
