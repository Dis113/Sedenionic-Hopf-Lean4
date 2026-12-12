import SedenionicHopf.CertAssemble
import SedenionicHopf.CertParityS
import SedenionicHopf.CertParityT
import SedenionicHopf.CertDivide
import SedenionicHopf.CertPositive

/-!
# A kernel-checked degree-167 interpolation witness

The vector data are candidates. The checks below supply every conjunct
of the real polynomial witness, including its exact origin ratio.
-/

namespace SedenionicHopf.CertWitness

open CertMix

theorem witness : Chapter20Rational.Witness :=
  CertAssemble.witness (s := CertS.values) (t := CertT.values) (g := g)
    (d := diff) (h := CertDivide.h) (u := u) (v := v)
    length_s length_t CertParityS.checked CertParityT.checked g_eq diff_eq
    CertDivide.division origin CertPositive.checked CertDivide.positive CertDivide.cross

end SedenionicHopf.CertWitness
