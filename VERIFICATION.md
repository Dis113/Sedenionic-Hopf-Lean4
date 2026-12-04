# Verification ledger

This ledger distinguishes a checked theorem from source code submitted for checking. A successful individual audit does not imply that the entire manuscript is certified.

## Verified mathematical results

Commit `905a2983ff58fec744b9cdc33c0b657f5077ef5e`, [run 47241685223](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47241685223).

| Audit | Declarations | Result |
| --- | ---: | --- |
| CoreAudit.lean | 15 | passed |
| AuditImage.lean | 6 | passed |
| AuditWitness.lean | 11 | passed |
| AuditDirectional.lean | 11 | passed |
| AuditRank.lean | 10 | passed |
| AuditFiberPlanes.lean | 9 | passed |
| AuditStability.lean | 14 | passed |
| AuditAnalytic.lean | 16 | passed (run 47257399941, analytic job) |
| AuditQuantumSupport.lean | 12 | passed (run 47261648433, quantum-support job) |
| **Total** | **104** | **passed** |

The audited declarations reported only the standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`). In particular the algebraic fiber classification, all three pair-completeness statements, necessary and sufficient image equations, the positive witness constructions, classification of the directional kernels, and ranks of the bundled linear first variation on the tangent hyperplane are checked.

Newly verified: the complete global square-root Hölder bound and optimality against every exponent greater than 1/2 for all three pairs; local sharpness at the collinear pole for the first pair; the exact equality of the critical fibers with entire unit spheres in real six- and seven-dimensional linear subspaces; the two scalar gap limits.

The spectral job successfully compiled `SpectralBlocks`, `MatrixSpectra`, and `TripleNormalForm`, but failed with a stack overflow in `CriticalGap`. The analytic job failed at nested-product typeclass synthesis. The full integration job therefore failed.

The analytic job in [run 47257399941](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/job/144788058868) successfully checked the actual Fréchet derivative, the norm-derivative tangent restriction, equality of all marked-pair ranks, and ranks 15, 10, 9. The quantum-support job failed at three associativity/definitional equality proof steps; revision 3.11 repairs those steps. The new repairs are not yet certified.

## Submitted repairs

Revision 3.9 replaces the concrete determinant-rescaling proofs with a theorem on arbitrary finite index types, specialized using a separate coefficient identity. It increases the typeclass search budget in the analytic derivative module, without changing theorem statements or adding assumptions. These changes remain pending a new CI result.

Revision 3.10 adds the proposed complex-density support proof for arbitrary subsets of marked blocks. This new module is not yet certified. Its compatibility predicate uses all real linear directions; reduction to the finite coordinate list and face dimensions are not yet formalized.

Revision 3.12 adds the finite-coordinate compatibility predicate and its equivalence to all real directions, plus the Clifford compression identity. These proof sources are pending CI.

Revision 3.13 adds proposed witness kernel proofs (including complex dimensions 1, 6, 7 and pair 01/triple equality). These are pending CI.

Revision 3.14 adds the proposed exact metric–witness identity (Lemma 6.1) for the actual Fréchet derivative of the triple and all three pairs. This is pending CI.

The repaired support theorem passed its 12-declaration audit in [run 47261648433](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47261648433/job/144802279034). This verifies support for matching all real linear directions in arbitrary selected blocks of the original complex observables. The finite coordinate reduction is a separate submitted proof.

Revision 3.15 adds the proposed actual Cayley–Dickson multiplication Gram identity, oriented bivector recovery and Hilbert–Schmidt secant identity (Theorem 11.1). Its Lean audit is pending.

## Remaining manuscript obligations

Even a green build of the submitted modules is not a full verification of all manuscript results. Remaining work includes checking the critical spectral gap proofs, projective fiber quotients, arbitrary-orientation spectral reduction, the full sharp finite-distance stability bounds, mixed-state support and tomography, global quotient topology, characteristic classes, multiplication-Gram readout and qutrit reduction, and the many-body model. See the manuscript for the precise statements.

## Reproduce

Use the pinned Lean and Mathlib revisions. Run `lake update`, `lake exe cache get`, and `lake build`. Run each `Audit*.lean` and `CoreAudit.lean` via `lake env lean`; apply `scripts/check_axioms.py` to the audit outputs. The GitHub Actions workflow performs the same steps by topic. The last completed partial audits remain inspectable through the pinned run above.
