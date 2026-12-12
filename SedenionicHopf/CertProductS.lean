import SedenionicHopf.CertFactors
import SedenionicHopf.CertSnapshot
import SedenionicHopf.CertS

/-!
# Multiply the primitive S vector by the interpolation polynomial

Store intermediate coefficients as literals. Check each equality by
kernel reduction before using it in the final product identity.
-/

namespace SedenionicHopf.CertProductS

open CertFactors
open scoped CertSnapshot

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false

private def p0 : List ℤ := eval% (applyNodes [103,108,109,111,112,117] CertS.values)
private theorem e0 : applyNodes [103,108,109,111,112,117] CertS.values = p0 := by decide +kernel

private def p1 : List ℤ := eval% (applyNodes [81,84,91,93,97,100] p0)
private theorem e1 : applyNodes [81,84,91,93,97,100] p0 = p1 := by decide +kernel

private def p2 : List ℤ := eval% (applyNodes [64,67,73,75,76,79] p1)
private theorem e2 : applyNodes [64,67,73,75,76,79] p1 = p2 := by decide +kernel

private def p3 : List ℤ := eval% (applyNodes [48,49,52,57,61,63] p2)
private theorem e3 : applyNodes [48,49,52,57,61,63] p2 = p3 := by decide +kernel

private def p4 : List ℤ := eval% (applyNodes [28,31,36,37,39,43] p3)
private theorem e4 : applyNodes [28,31,36,37,39,43] p3 = p4 := by decide +kernel

private def p5 : List ℤ := eval% (applyNodes [13,16,19,21,25,27] p4)
private theorem e5 : applyNodes [13,16,19,21,25,27] p4 = p5 := by decide +kernel

private def p6 : List ℤ := eval% (applyNodes [3,4,7,9,12] p5)
private theorem e6 : applyNodes [3,4,7,9,12] p5 = p6 := by decide +kernel

def expanded : List ℤ := eval% (CertPoly.lin a (-b) p6)

theorem exact_product : product CertS.values = expanded := by
  change CertPoly.lin a (-b) (applyNodes [3,4,7,9,12] (applyNodes [13,16,19,21,25,27] (applyNodes [28,31,36,37,39,43] (applyNodes [48,49,52,57,61,63] (applyNodes [64,67,73,75,76,79] (applyNodes [81,84,91,93,97,100] (applyNodes [103,108,109,111,112,117] CertS.values))))))) = expanded
  rw [e0,e1,e2,e3,e4,e5,e6]
  decide +kernel

end SedenionicHopf.CertProductS
