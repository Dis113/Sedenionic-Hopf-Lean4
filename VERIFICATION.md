# Verification ledger

This ledger distinguishes a checked theorem from source code submitted for checking. A successful individual audit does not imply that the entire manuscript is certified.

## Last completed verification with audited mathematical results

Commit `d3adae0bb1ac5ebf1ca14d404df4427d6d58ebc8`, [run 47161076018](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47161076018).

| Audit | Declarations | Result |
| --- | ---: | --- |
| CoreAudit.lean | 15 | passed |
| AuditImage.lean | 6 | passed |
| AuditWitness.lean | 11 | passed |
| AuditDirectional.lean | 11 | passed |
| AuditRank.lean | 10 | passed |
| **Total** | **53** | **passed** |

The audited declarations reported only the standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`). In particular the algebraic fiber classification, all three pair-completeness statements, necessary and sufficient image equations, the positive witness constructions, classification of the directional kernels, and ranks of the bundled linear first variation on the tangent hyperplane are checked.

The same run successfully compiled `Gaps`, `Completion`, `SpectralBlocks`, `MatrixSpectra`, and `TripleNormalForm`, but the complete stability and spectral audits did not pass. The entire run failed in `Sharpness` and `CriticalGap`.

## Submitted repairs and additions

- Commit `af291f0f1eb8f8280f6ef16cbc4202060bb4b296`: repair the remaining sharpness proof, determinant rescaling and collinear endpoint; separate CI jobs by topic.
- Commit `98315df7f323471cf8552cb26d0eb72cd42753e6`: add an analytic Fréchet derivative and original marked-coordinate rank proof, with a separate axiom audit.

These revisions are **not yet certified**. In particular do not equate the checked linearized Fourier ranks with a checked derivative of the original map until the analytic audit passes.

The additional FiberPlanes proof source constructs the full unit-sphere fibers of six- and seven-dimensional real planes. Its separate audit has not run yet either.

## Remaining manuscript obligations

Even a green build of the submitted modules is not a full verification of all manuscript results. Remaining work includes checking the new fiber unit-sphere subspace identifications and formalizing their projective quotients, arbitrary-orientation spectral reduction, the full sharp finite-distance stability bounds, mixed-state support and tomography, global quotient topology, characteristic classes, multiplication-Gram readout and qutrit reduction, and the many-body model. See the manuscript for the precise statements.

## Reproduce

Use the pinned Lean and Mathlib revisions. Run `lake update`, `lake exe cache get`, and `lake build`. Run each `Audit*.lean` and `CoreAudit.lean` via `lake env lean`; apply `scripts/check_axioms.py` to the audit outputs. The GitHub Actions workflow performs the same steps by topic. The last completed partial audits remain inspectable through the pinned run above.
