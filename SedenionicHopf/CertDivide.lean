import SedenionicHopf.CertMix
import SedenionicHopf.CertShiftCore
import SedenionicHopf.RationalDigits

/-!
# Exact divisibility, the 84 positive coefficients and the fraction

Multiplication by the linear factor checks the whole dividend,
including its leading coefficient.
-/

namespace SedenionicHopf.CertDivide

open CertMix CertFactors CertPoly CertShiftCore RationalDigits
open scoped CertSnapshot

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

def h : List ℤ := eval% (quotient diff)

theorem division : diff = lin a (-b) h := by decide +kernel

theorem positive : allPositive h = true := by decide +kernel

theorem cross : g.getD 0 0 * (den:ℤ) = (4 * b * h.getD 0 0) * (num:ℤ) := by
  decide +kernel

end SedenionicHopf.CertDivide
