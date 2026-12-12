import SedenionicHopf.Chapter20Certificate
import Lean.Util.CollectAxioms

/-!
Check the proof dependencies of the width statement. Run from the repository
root with `lake env lean verification/2026-12-12-polynomial-witness/ProofDependencies.lean`.
The main axiom audit is independent of this additional check.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``SedenionicHopf.Chapter20Certificate.corollary_20_21a).run env).run {}
  for n in [``SedenionicHopf.CertDivide.cross,
            ``SedenionicHopf.CertDivide.division, ``SedenionicHopf.CertDivide.positive,
            ``SedenionicHopf.CertPositive.checked, ``SedenionicHopf.CertMix.origin,
            ``SedenionicHopf.CertParityS.checked, ``SedenionicHopf.CertParityT.checked,
            ``SedenionicHopf.CertDegree.degrees, ``SedenionicHopf.CertWitness.witness,
            ``SedenionicHopf.RationalCheck.width,
            ``SedenionicHopf.RationalNodes.certificate_pair] do
    unless s.visited.contains n do throwError "missing dependency {n}"
    logInfo m!"Verified dependency of corollary_20_21a on {n}"
