import SedenionicHopf.CertMix
import SedenionicHopf.CertShiftBlock

/-!
# Positivity at all 85 shifted indices

Carry the exact scaled shift from the highest coefficients to the
constant term. Only the literal lists proposed by eval% are stored.
Each block is independently checked by the kernel.
-/

namespace SedenionicHopf.CertPositive

open CertMix CertShiftCore CertShiftBlock
open scoped CertSnapshot

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem e85 : shift (g.drop 85) = [] := start length_g.le

private def p77 : List ℤ := eval% (block g 77 8 [])
private theorem e77 : shift (g.drop 77) = p77 :=
  step (j := 8) e85 (by decide +kernel)

private def p69 : List ℤ := eval% (block g 69 8 p77)
private theorem e69 : shift (g.drop 69) = p69 :=
  step (j := 8) e77 (by decide +kernel)

private def p61 : List ℤ := eval% (block g 61 8 p69)
private theorem e61 : shift (g.drop 61) = p61 :=
  step (j := 8) e69 (by decide +kernel)

private def p53 : List ℤ := eval% (block g 53 8 p61)
private theorem e53 : shift (g.drop 53) = p53 :=
  step (j := 8) e61 (by decide +kernel)

private def p45 : List ℤ := eval% (block g 45 8 p53)
private theorem e45 : shift (g.drop 45) = p45 :=
  step (j := 8) e53 (by decide +kernel)

private def p37 : List ℤ := eval% (block g 37 8 p45)
private theorem e37 : shift (g.drop 37) = p37 :=
  step (j := 8) e45 (by decide +kernel)

private def p29 : List ℤ := eval% (block g 29 8 p37)
private theorem e29 : shift (g.drop 29) = p29 :=
  step (j := 8) e37 (by decide +kernel)

private def p21 : List ℤ := eval% (block g 21 8 p29)
private theorem e21 : shift (g.drop 21) = p21 :=
  step (j := 8) e29 (by decide +kernel)

private def p13 : List ℤ := eval% (block g 13 8 p21)
private theorem e13 : shift (g.drop 13) = p13 :=
  step (j := 8) e21 (by decide +kernel)

private def p5 : List ℤ := eval% (block g 5 8 p13)
private theorem e5 : shift (g.drop 5) = p5 :=
  step (j := 8) e13 (by decide +kernel)

private def p0 : List ℤ := eval% (block g 0 5 p5)
private theorem e0 : shift (g.drop 0) = p0 :=
  step (j := 5) e5 (by decide +kernel)

theorem checked : allPositive (shift g) = true := finish e0 (by decide +kernel)

end SedenionicHopf.CertPositive
