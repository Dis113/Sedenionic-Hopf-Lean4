import SedenionicHopf.CertNodes
import SedenionicHopf.RationalDigits

/-!
# The rational test at the origin

Only the constant terms enter the ratio. Transfer the integer cross
multiplication to the real polynomial evaluations without expanding
either decimal integer in the algebraic argument.
-/

namespace SedenionicHopf.CertOrigin

open CertPoly

theorem origin {g : List ℤ} (hp : 0 < g.getD 0 0) : 0 < (poly g).eval 0 := by
  rw [eval_zero]
  exact Int.cast_pos.mpr hp

theorem cross_nat {g h : List ℤ} {num den : ℕ}
    (hc : g.getD 0 0 * (den:ℤ) = (4 * CertNodes.b * h.getD 0 0) * (num:ℤ)) :
    (poly g).eval 0 * den = (4 * RationalNodes.B * (poly h).eval 0) * num := by
  rw [eval_zero,eval_zero,← CertNodes.cast_b]
  exact_mod_cast hc

theorem cross {g h : List ℤ}
    (hc : g.getD 0 0 * (RationalDigits.den:ℤ) =
      (4 * CertNodes.b * h.getD 0 0) * (RationalDigits.num:ℤ)) :
    (poly g).eval 0 * RationalDigits.den =
      (4 * RationalNodes.B * (poly h).eval 0) * RationalDigits.num :=
  cross_nat hc

end SedenionicHopf.CertOrigin
