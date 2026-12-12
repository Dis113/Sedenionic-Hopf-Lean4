# Verification ledger

## Current status

**Twenty-two of the 47 results in the Chapter 20 map have Lean proofs under their stated hypotheses.** The numbering follows version 4.15. The proofs from Theorem 20.19 through Corollary 20.21a use version 4.17. The completed entries are 20.2 through 20.21, plus 20.9a and 20.21a. The [result map](docs/CHAPTER20_FORMALIZATION.md) lists the other 25 and the progress on each. All three lower bounds in 20.1 and the rational planar interval are unconditional. The sharp limit equalities in 20.1 require additional Fourier tests.

## Lemma 20.21 and Corollary 20.21a, version 4.17, 12 December 2026

[CertWitness.witness](SedenionicHopf/CertWitness.lean) discharges
`Chapter20Rational.Witness`. The [joint theorem](SedenionicHopf/Chapter20Certificate.lean)
`realization` exhibits a single radial Schwartz function and the two
polynomials of degree 167. It identifies the Fourier pair, the ratio at
zero and the strict integer enclosure. The declarations `lemma_20_21`
and `corollary_20_21a` have no witness or sharpness hypotheses.

The [manifest](verification/2026-12-12-polynomial-witness/manifest.json)
records the base revision, sources and local evidence. The certificate
and its transitive imports span 533 project modules.
Lean 4.19.0 compiled all 24 new modules and the 13 modules of the
rational reduction with warnings treated as errors. The two local audits
cover 88 new declarations and all 67 previously audited declarations
in the reduction. The [combined audit](verification/2026-12-12-polynomial-witness/check_chapter.py)
checks the union of the axioms across all 42 chapter audits and confirms
that the proof of 20.21a depends on the polynomial checks, the cross
product and the Fourier pair. The earlier checkpoint below records the
initial conditional proof.

| Local report | Scope |
|---|---|
| [Certificate audit](verification/2026-12-12-polynomial-witness/Chapter20Certificate.txt) | 85 public declarations from 24 new modules, using only standard Lean axioms. |
| [Reduction audit](verification/2026-12-12-polynomial-witness/Chapter20Rational.txt) | 70 declarations, including the two Fourier-pair refinements and the exact origin ratio. |
| [Chapter coverage](verification/2026-12-12-polynomial-witness/coverage.txt) | 2,941 public declarations in 633 modules across 42 audits. |
| [Proof dependencies](verification/2026-12-12-polynomial-witness/combined.txt) | All 2,941 selected declarations together use only the three standard axioms. The proof of 20.21a reaches all 11 selected dependencies. |
| [Independent reconstruction](verification/2026-12-12-polynomial-witness/arithmetic.txt) | Both parity systems, 169 positive coefficients, the strict width and byte-for-byte comparison of the four numerical input files. |
| [Integer calculations](verification/2026-12-12-polynomial-witness/gram.txt) | 4,096 left-action entries and 34,816 Gram entries. |

## Initial reduction of 20.21 and 20.21a, 11 December 2026

The [analytic reduction](SedenionicHopf/Chapter20Rational.lean) assumes
`Chapter20Rational.Witness`. Lean checks the finite Laguerre identities,
the Gaussian Fourier formula, the existence of a Schwartz representative
and the sign argument from finite polynomial data. The [width proof](SedenionicHopf/RationalCheck.lean)
for the stored fraction has no witness hypothesis. At this checkpoint the link
between the polynomial data and the fraction was still open.

The [manifest](verification/2026-12-11-rational-test/manifest.json)
includes the pinned revisions, sources and verification outputs. The
final import closure has 509 project modules. All 13 additions compiled
under Lean 4.19.0 with warnings treated as errors.

| Local report | Scope |
|---|---|
| [Axioms](verification/2026-12-11-rational-test/Chapter20Rational.txt) | 67 public declarations with only the standard Lean axioms. |
| [External arithmetic](verification/2026-12-11-rational-test/arithmetic.txt) | 42 shells, ranks 83 and 84, both parity checks, 169 signs, strict width and exact regeneration of the 400,809-byte Lean source. |
| [Chapter coverage](verification/2026-12-11-rational-test/coverage.txt) | 2,853 public declarations in 609 modules across 41 audits. |
| [Integer calculations](verification/2026-12-11-rational-test/gram.txt) | 4,096 left-action entries and 34,816 Gram entries. |

## Corollary 20.20, version 4.17, 11 December 2026

[Chapter20Moments.corollary_20_20](SedenionicHopf/Chapter20Moments.lean)
proves (20.45) for every $1\le p\le\infty$, the least positive
dimension laws for both the moment error and the capacity gap, and
the bounded remainder for $p\ge2$ in the moment problem. It uses the
sharp planar test of 20.1. The exponent checks at $1,4/3,2,\infty$
are in `Chapter20Moments.endpoints`. The lower bound for general tests
and the unconditional Gaussian specialization are in
[MomentLower](SedenionicHopf/MomentLower.lean).

The [manifest](verification/2026-12-11-error-moments/manifest.json)
records the pinned revisions and hashes. The import closure contains
496 project modules. All 31 new modules compiled with their repository
imports in Lean 4.19.0 with warnings treated as errors. GitHub Actions
runs the full build and all audits separately.

| Local report | Scope |
|---|---|
| [Axioms](verification/2026-12-11-error-moments/Chapter20Moments.txt) | All 99 new public declarations use at most `propext`, `Classical.choice` and `Quot.sound`. |
| [Chapter coverage](verification/2026-12-11-error-moments/coverage.txt) | 2,786 public declarations in 596 modules selected exactly once by 40 audits. |
| [Integer calculations](verification/2026-12-11-error-moments/gram.txt) | 4,096 left-action entries and 34,816 Gram entries. |

## Theorem 20.19, version 4.17, 11 December 2026

[Chapter20HopfDamping.theorem_20_19](SedenionicHopf/Chapter20HopfDamping.lean)
establishes (20.43) for $n\ge2$. It gives the same positive constant
for every admissible map on every ball of radius $Q^3$ and for the
capacity gap. The test assumptions are Fourier nonnegativity, positivity
of the Fourier transform at zero, reality and the exterior sign.
The declaration `elementary` instantiates the theorem with the Gaussian
certificate.

The [local manifest](verification/2026-12-11-hopf-damping/manifest.json)
records the sources, pinned revisions, object hashes and reports. The
final theorem has 444 project modules in its import closure. All 30 new
modules compiled with their original imports under Lean 4.19.0 with
warnings treated as errors. The three audits below cover 113 new public
declarations. Their only axioms are `propext`, `Classical.choice` and
`Quot.sound`. GitHub Actions checks the complete repository separately.

| Local report | Scope |
|---|---|
| [Damped pairing](verification/2026-12-11-hopf-damping/Chapter20SphereDamping.txt) | 83 declarations in 16 modules, including spectral localization at $r-26/R$. |
| [Annular bound](verification/2026-12-11-hopf-damping/Chapter20SphereAnnulus.txt) | 25 declarations in 10 modules, including transverse contraction and the zero-mass case. |
| [Final transfer](verification/2026-12-11-hopf-damping/Chapter20HopfDamping.txt) | 5 declarations in 4 modules, including the theorem and the Gaussian specialization. |
| [Chapter coverage](verification/2026-12-11-hopf-damping/coverage.txt) | 2,687 public declarations in 565 modules, selected exactly once by 39 audits. |
| [Integer calculations](verification/2026-12-11-hopf-damping/gram.txt) | 4,096 left-action entries and 34,816 Gram entries. |

## Spherical tree in Theorem 20.19, version 4.17, 11 December 2026

[Chapter20SphereTree](SedenionicHopf/Chapter20SphereTree.lean) proves
both level estimates, the dyadic weight sum and a pointwise damped
telescope for a sampled family. The integrated pairing and the removal
of damping were completed in the subsequent proof of Theorem 20.19.

The [focused local check](verification/2026-12-11-sphere-tree/manifest.json)
used Lean 4.19.0 with warnings treated as errors. Two new modules compiled
with the original imports. Seven used a reduced set of imports containing
the dependencies and their proofs. All nine module bodies match the
repository sources after removing import lines. This check does not cover
the complete repository import graph. GitHub Actions runs that build
and the full audits separately.

| Local check | Scope |
|---|---|
| [Axiom reports](verification/2026-12-11-sphere-tree/SphereTree.txt) | 54 new declarations and the two packing lemmas made public. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| [Source coverage](verification/2026-12-11-sphere-tree/coverage.txt) | 2,574 public declarations across 535 modules, covered exactly once by 36 chapter audits. |
| [Integer check](verification/2026-12-11-sphere-tree/gram.txt) | Independent multiplication and Gram calculations. |

## Shifted tubes in Theorem 20.19 checked on 11 December 2026

[Chapter20ShiftedTubes.hopfpack39](SedenionicHopf/Chapter20ShiftedTubes.lean)
proves the square bound for the sum of all centered tube averages.
The earlier packet energy and outward tail estimates hold for the
same witnesses. Spherical damping, corrections and the final transfer
remain open.

| Local check | Scope |
|---|---|
| [Separate module checks](verification/2026-12-11-shifted-tubes/build.txt) | All 28 new modules compiled with Lean 4.19.0 and warnings treated as errors. |
| [Individual axiom reports](verification/2026-12-11-shifted-tubes/ShiftedTubes.txt) | 93 declarations checked against [AuditChapter20ShiftedTubes.lean](AuditChapter20ShiftedTubes.lean). |
| [Combined audit scope](verification/2026-12-11-shifted-tubes/composition.txt) | The 498 parent modules match the [prior traversal](verification/2026-12-11-hopf-directions/joint.txt) by source and compiled hashes. Its 2,425 declarations and the new 93 cover the chapter with only `propext`, `Quot.sound` and `Classical.choice`. |
| [Source coverage](verification/2026-12-11-shifted-tubes/coverage.txt) | All 2,518 public declarations selected exactly once by 35 chapter audits. |
| [Integer check](verification/2026-12-11-shifted-tubes/gram.txt) | Independent multiplication and Gram check. |

The [manifest](verification/2026-12-11-shifted-tubes/manifest.json)
records the source, compiler output and audit hashes. The earlier
[shared session](verification/2026-12-11-shifted-tubes/session.txt)
checked 27 module bodies. Individual compilation found a missing
import for `Real.pi_gt_three` in `TubeGaussian`, which is now explicit.
GitHub Actions checks the full repository separately.

## First packet estimate in Theorem 20.19 checked on 11 December 2026

[Chapter20HopfDirections.geometry and packets](SedenionicHopf/Chapter20HopfDirections.lean)
construct one direction set for all thin bands and apply the multipliers
to the centered spectrum. Lean verifies the summed half-space tails,
the bound on the sum of squared packet norms and the reduction of
`SliceNeed.part` to a physical pairing. The shifted tube estimate was still open at this stage.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-hopf-directions/build.txt) | All 498 targets after building the [16 new modules](verification/2026-12-11-hopf-directions/dependencies.txt). |
| [Packet audit](verification/2026-12-11-hopf-directions/HopfDirections.txt) | 53 declarations checked against [AuditChapter20HopfDirections.lean](AuditChapter20HopfDirections.lean). |
| [Source coverage](verification/2026-12-11-hopf-directions/coverage.txt) | All 2,425 public declarations selected exactly once by 34 chapter audits. |
| [Joint traversal](verification/2026-12-11-hopf-directions/joint.txt) | The only axioms are `propext`, `Quot.sound` and `Classical.choice`. |
| [Integer check](verification/2026-12-11-hopf-directions/gram.txt) | Independent multiplication and Gram check. |

The [manifest](verification/2026-12-11-hopf-directions/manifest.json)
records the scope and hashes. GitHub Actions runs the full library
build and all 55 repository audits separately.

## Theorem 20.17 checked on 11 December 2026

[Chapter20Damping.theorem_20_17](SedenionicHopf/Chapter20Damping.lean)
bounds the absolute mean error on every open disk of radius $d^3$,
including maps with infinite total error. The same module proves a
real integral version, a capacity gap estimate for each admissible test
and the unconditional Gaussian specialization. The second conclusion
`second34` uses the sharp planar Fourier test of 20.1 as an explicit
hypothesis. Its existence remains open.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-damping/build.txt) | All 482 targets after building the [24 new modules](verification/2026-12-11-damping/dependencies.txt) in dependency order. |
| [Theorem 20.17 audit](verification/2026-12-11-damping/Damping.txt) | 54 declarations checked against [AuditChapter20Damping.lean](AuditChapter20Damping.lean). |
| [Source coverage](verification/2026-12-11-damping/coverage.txt) | All 2,372 public declarations selected exactly once by 33 chapter audits. |
| [Joint traversal](verification/2026-12-11-damping/joint.txt) | The only axioms are `propext`, `Quot.sound` and `Classical.choice`. |
| [Integer check](verification/2026-12-11-damping/gram.txt) | Independent multiplication and Gram check. |

The [manifest](verification/2026-12-11-damping/manifest.json) records
the parent, toolchain, source and build hashes, and verification logs.
GitHub Actions runs the full library build and the 54 repository audits
separately.

## Lemma 20.18 and the annular test checked on 11 December 2026

[Chapter20Directional.lemma_20_18](SedenionicHopf/Chapter20Directional.lean)
proves the two-term inequality on the full interval $1\le p\le2$.
[Chapter20DampedTest.annular](SedenionicHopf/Chapter20DampedTest.lean)
specializes it to nonnegative covers and optimizes the threshold at $p=1$.
The [chapter map](docs/CHAPTER20_FORMALIZATION.md) explains how 20.17 applies this result to the centered bands.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-directional/build.txt) | All 458 targets after building the [43 new modules](verification/2026-12-11-directional/dependencies.txt) in dependency order. |
| [Directional audit](verification/2026-12-11-directional/Directional.txt) | 194 declarations checked against [AuditChapter20Directional.lean](AuditChapter20Directional.lean). |
| [Annular test audit](verification/2026-12-11-directional/DampedTest.txt) | 3 declarations checked against [AuditChapter20DampedTest.lean](AuditChapter20DampedTest.lean). |
| [Source coverage](verification/2026-12-11-directional/coverage.txt) | All 2,318 public declarations selected exactly once by 32 chapter audits. |
| [Joint traversal](verification/2026-12-11-directional/joint.txt) | The axiom union is limited to the three standard axioms of Lean. |
| [Integer check](verification/2026-12-11-directional/gram.txt) | Independent multiplication and Gram check. |

The [manifest](verification/2026-12-11-directional/manifest.json)
identifies the parent commit, toolchain, source and build hashes and
verification logs. GitHub Actions runs the full library build and the
53 repository audits separately.

## Lemma 20.16 checked on 11 December 2026

[Chapter20Packet.lemma_20_16](SedenionicHopf/Chapter20Packet.lean) proves
integrability and uniform estimates for the planar packets, including
the square function with measurable nonnegative averaging kernels.
The [proof guide](docs/CHAPTER20_FORMALIZATION.md) records the scale,
cap, separation and regularity hypotheses. This supplies the packet estimates used in the proof of Theorem 20.17.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-packets/build.txt) | All 415 targets after [building the 26 new modules](verification/2026-12-11-packets/dependencies.txt) in dependency order. |
| [Packet audit](verification/2026-12-11-packets/Packet.txt) | All 86 new declarations checked against the [audit source](AuditChapter20Packet.lean). |
| [Source coverage](verification/2026-12-11-packets/coverage.txt) | 2,121 chapter declarations selected exactly once by 30 audits. |
| [Joint traversal](verification/2026-12-11-packets/joint.txt) | Axiom dependencies of the entire chapter selection. |
| [Single-session replay](verification/2026-12-11-packets/replay.txt) | The [replay script](verification/2026-12-11-packets/check_packets.py) also checks the 26 packet sources and their axiom union together. |
| [Integer check](verification/2026-12-11-packets/gram.txt) | Independent multiplication and Gram check. |

The [manifest](verification/2026-12-11-packets/manifest.json) records the
proof commit, source and build hashes, checks and scope. GitHub Actions
checks the root library and all repository audits separately.

## Corollary 20.15 checked on 11 December 2026

The [verification record](verification/2026-12-11-slicing/manifest.json)
extends [PR 22](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/22)
at [751db7ed](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/751db7ed064e34ccfe5db0eb9d03d3903194bd87).

[Chapter20Slicing.corollary_20_15](SedenionicHopf/Chapter20Slicing.lean)
proves the bound $c_{a,n} Q^{7/4-n} e^{-B(a)Q}$ for the capacity gap
and the mean deficit on every ball of radius $Q^3$, where $Q=d^{1/n}$
and $n\ge1$. Its hypotheses allow real, nonradial admissible tests.
The declaration `elementary` supplies a Gaussian witness in each dimension.

[The sliced Fourier estimate](SedenionicHopf/Chapter20SliceRestriction.lean)
uses [affine planes](SedenionicHopf/SlicePlane.lean) and
[averaging in the offset](SedenionicHopf/SliceFubini.lean). Its exterior
coefficient is independent of the radius. [The cap estimates](SedenionicHopf/Chapter20SliceCaps.lean)
and [summing the bands](SedenionicHopf/SliceSum.lean) yield the extra
factor $Q^{1/4}$ over 20.13.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-slicing/build.txt) | All 389 targets after the [initial dependencies](verification/2026-12-11-slicing/dependencies.txt) and [transfer](verification/2026-12-11-slicing/transfer.txt) builds. These built all 25 new modules. |
| [Slicing audit](verification/2026-12-11-slicing/Slicing.txt) | All 49 new public declarations. |
| [Source coverage](verification/2026-12-11-slicing/coverage.txt) | All 2,035 public chapter declarations selected exactly once across 29 audits. |
| [Joint axiom check](verification/2026-12-11-slicing/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-slicing/gram.txt) | Passed. |

GitHub Actions checks the entire library separately. The following
commands reproduce the local build and audit from the repository root.

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
lake env lean AuditChapter20Slicing.lean > Slicing.log
python3 scripts/check_axioms.py --source AuditChapter20Slicing.lean Slicing.log
python3 scripts/check_multiplication_gram.py
```

## Theorem 20.14 checked on 11 December 2026

The [verification record](verification/2026-12-11-planar/manifest.json)
extends [PR 21](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/21)
at [4ca1fe88](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/4ca1fe88f448d7a21d61697d26fea4e9cac43abe).

[Chapter20Planar.theorem_20_14](SedenionicHopf/Chapter20Planar.lean)
proves the lower bound $c_a d^{3/4} e^{-B(a)d}$ on every local mean
deficit at radius $d^3$ and on the capacity gap. It applies to all
admissible real planar tests. The sharp exponent $\pi/\sqrt3$ uses
the test hypothesis from 20.1. The exponent $2$ follows from the
explicit Gaussian construction without any certificate hypothesis.

[The global patch bound](SedenionicHopf/Chapter20GlobalPatch.lean)
controls the deconvolved mass in all dimensions. [The real frequency
shift](SedenionicHopf/CapModulation.lean) gives the weighted estimate
for the localized trace. The resulting proofs of
[`GlobalMass`](SedenionicHopf/Chapter20GlobalMass.lean) and
[`LocalCap`](SedenionicHopf/Chapter20LocalCap.lean) supply both
inputs of the planar transfer.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-planar/build.txt) | All 364 chapter targets, including 12 new modules. |
| [Planar audit](verification/2026-12-11-planar/Planar.txt) | All 20 new public declarations. |
| [Source coverage](verification/2026-12-11-planar/coverage.txt) | All 1,986 public chapter declarations selected exactly once across 28 audits. |
| [Joint axiom check](verification/2026-12-11-planar/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-planar/gram.txt) | Passed. |

GitHub Actions checks the entire library separately. The following
commands reproduce the local build and audit from the repository root.

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
lake env lean AuditChapter20Planar.lean > Planar.log
python3 scripts/check_axioms.py --source AuditChapter20Planar.lean Planar.log
python3 scripts/check_multiplication_gram.py
```

## Planar restriction checked on 11 December 2026

The [verification record](verification/2026-12-11-restriction/manifest.json)
extends [PR 20](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/20)
at [547b890a](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/547b890a290b863e43a20928d0ba0c6b1dcd3e00).

[Chapter20Restriction.restrict33](SedenionicHopf/Chapter20Restriction.lean)
proves the planar Fourier inequality. The audit also covers
[the Gaussian center identity](SedenionicHopf/RestrictGaussianAverage.lean)
and [the weighted annular sum](SedenionicHopf/Chapter20Need.lean).
[The transfer to capacity](SedenionicHopf/Chapter20RestrictionTransfer.lean)
took `LocalCap` and `GlobalMass` as hypotheses. At this stage, the
proofs for the actual lift remained open and 20.14 was partial.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-restriction/build.txt) | All 352 chapter targets, including 31 new modules. |
| [Restriction audit](verification/2026-12-11-restriction/Restriction.txt) | All 72 new public declarations. |
| [Source coverage](verification/2026-12-11-restriction/coverage.txt) | All 1,966 public chapter declarations selected exactly once across 27 audits. |
| [Joint axiom check](verification/2026-12-11-restriction/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-restriction/gram.txt) | Passed. |

GitHub Actions checks the entire library separately. The following
commands reproduce the local build and audit from the repository root.

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
lake env lean AuditChapter20Restriction.lean > Restriction.log
python3 scripts/check_axioms.py --source AuditChapter20Restriction.lean Restriction.log
python3 scripts/check_multiplication_gram.py
```

## Theorem 20.13 checked on 11 December 2026

The [verification record](verification/2026-12-11-mean/manifest.json)
extends [PR 19](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/19)
at [61abf249](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/61abf249d3d17d8463c7faf4cab8284ad4524694).

[Chapter20Mean.theorem_20_13](SedenionicHopf/Chapter20Mean.lean)
gives a common positive constant in the local and capacity bounds of
order $Q^{3/2-n}e^{-B(a)Q}$. The test is a real-valued Schwartz function
with nonnegative Fourier transform, positive Fourier value at zero
and nonpositive values outside the open unit ball.
[Chapter20Dual.dual33](SedenionicHopf/Chapter20Dual.lean) establishes
the pointwise inverse Fourier estimate for the actual Bargmann lift.

| Local check | Scope |
|---|---|
| [Chapter build](verification/2026-12-11-mean/build.txt) | All 321 chapter targets, including 19 new modules. |
| [First-moment theorem audit](verification/2026-12-11-mean/Mean.txt) | All 53 new public declarations, including the cutoff and the main theorem. |
| [Source coverage](verification/2026-12-11-mean/coverage.txt) | All 1,894 public chapter declarations selected exactly once across 26 audits. |
| [Joint axiom check](verification/2026-12-11-mean/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-mean/gram.txt) | Passed. |

GitHub Actions checks the entire library separately. To repeat the
chapter build and the checks for this result, run

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
lake env lean AuditChapter20Mean.lean > Mean.log
python3 scripts/check_axioms.py --source AuditChapter20Mean.lean Mean.log
python3 scripts/check_multiplication_gram.py
```

## Patch estimates checked on 11 December 2026

The [local record](verification/2026-12-11-patch/manifest.json) extends
[PR 18](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/18) at
[c5fd9425](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/c5fd9425af76266ea5fd176be7c1127c229ece19).
[Chapter20Patch.patch33](SedenionicHopf/Chapter20Patch.lean) proves the
product integral and operator norm bounds for the same matrix field.
The proof allows arbitrary centers and all dimensions of the target.
[Chapter20WeightedCorrelation.weighted](SedenionicHopf/Chapter20WeightedCorrelation.lean)
also proves the first weighted estimate in the argument for `dual33`.
At that stage the inverse kernel estimate, reconstruction, pairing and
global transfer were still open.

| Local check | Scope |
|---|---|
| [Initial build](verification/2026-12-11-patch/prebuild.txt) and [final chapter build](verification/2026-12-11-patch/build.txt) | All 302 chapter targets including 13 new modules. |
| [Patch audit](verification/2026-12-11-patch/Patch.txt) | All 49 new public declarations. |
| [Source coverage](verification/2026-12-11-patch/coverage.txt) | All 1,841 public chapter declarations selected exactly once across 25 audits. |
| [Joint axiom check](verification/2026-12-11-patch/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-patch/gram.txt) | Passed. |

The chapter build, coverage and joint checks above also apply here.
Run the new audit with

```bash
lake env lean AuditChapter20Patch.lean > Patch.log
python3 scripts/check_axioms.py --source AuditChapter20Patch.lean Patch.log
```

## First-moment estimates checked on 11 December 2026

The [local record](verification/2026-12-11-mean-window/manifest.json)
extends [PR 17](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/17)
at [c4a1a239](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/c4a1a23996de7729d8711678fc6a25181a18fa6a).
GitHub Actions checks the full library separately.

[Chapter20MeanWindow.smoothL133](SedenionicHopf/Chapter20MeanWindow.lean)
proves the filtered L¹ estimate with arbitrary polynomial savings.
[Chapter20FirstMoment.centered](SedenionicHopf/Chapter20FirstMoment.lean)
gives both this estimate and the spectral moment lower bound for the
same lift. At this stage the patch and dual estimates, the pairing
and the global transfer were still open.

| Local check | Scope |
|---|---|
| [Dependency build](verification/2026-12-11-mean-window/prebuild.txt), [kernel build](verification/2026-12-11-mean-window/kernels.txt) and [chapter build](verification/2026-12-11-mean-window/build.txt) | All 289 chapter targets including 15 new modules. |
| [First moment](verification/2026-12-11-mean-window/FirstMoment.txt) | 57 new public declarations. |
| [Window derivative audit](verification/2026-12-11-mean-window/WindowDerivative.txt) | 55 declarations including the shared finite descent. |
| [Source coverage](verification/2026-12-11-mean-window/coverage.txt) | All 1,792 public chapter declarations selected exactly once across 24 audits. |
| [Joint axiom check](verification/2026-12-11-mean-window/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-mean-window/gram.txt) | Passed. |

To repeat the chapter checks with the pinned dependencies, run

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
for name in FirstMoment WindowDerivative; do
  lake env lean "AuditChapter20$name.lean" > "$name.log"
  python3 scripts/check_axioms.py --source "AuditChapter20$name.lean" "$name.log"
done
python3 scripts/check_multiplication_gram.py
```

## Theorem 20.2 checked on 11 December 2026

The [verification record](verification/2026-12-11-quadratic/manifest.json)
extends [PR 16](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/16)
at [a4c06911](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/a4c069117bd0dd4e4e3602b61573c3833fb3cf0c).
It records the source hashes, the hashes of the 274 local chapter modules,
the builds and the audits. GitHub Actions checks integration with the rest
of the library separately.

[Chapter20Quadratic.theorem_20_2](SedenionicHopf/Chapter20Quadratic.lean)
gives the normalized error bound on perfect powers and the two estimates
through arbitrary target dimensions. The planar specialization evaluates
the leading coefficient and rate. The lower bounds use the sharp radial
Schwartz tests of the manuscript. Their existence remains open in Lean
in this repository. The theta upper estimates and all shell counts are
unconditional. [LeechShell.card_shell](SedenionicHopf/LeechShell.lean)
counts 196560 vectors in the same shell used for 20.2 and 20.12.

| Local check | Scope |
|---|---|
| [Dependency build](verification/2026-12-11-quadratic/prebuild.txt) and [chapter build](verification/2026-12-11-quadratic/build.txt) | All 274 chapter targets, including 15 new modules. |
| [Quadratic](verification/2026-12-11-quadratic/Quadratic.txt) and [Leech](verification/2026-12-11-quadratic/LeechShell.txt) audits | 43 and 41 declarations respectively. |
| [Extended lattice audit](verification/2026-12-11-quadratic/Kissing.txt) | 38 declarations including two new polarization declarations. |
| [Source coverage](verification/2026-12-11-quadratic/coverage.txt) | All 1,734 public chapter declarations selected exactly once across 23 audits. |
| [Joint axiom check](verification/2026-12-11-quadratic/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-quadratic/gram.txt) | Passed. |

## Corollary 20.12 and the lower bound in 20.2 checked on 11 December 2026

The [local record](verification/2026-12-11-concentration/manifest.json)
extends [PR 15](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/15)
at [b4a55710](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/b4a5571006ed57e3d5c77d9d0176cc707517458b).
The [full workflow on that parent](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48650213565)
passed. The new commit has a separate integration run.

[Chapter20Concentration](SedenionicHopf/Chapter20Concentration.lean)
proves the mass and moment estimate and the shrinking-band limit.
The sequence of projective maps is indexed by positive target dimensions.
[Chapter20QuadraticLower](SedenionicHopf/Chapter20QuadraticLower.lean)
and [Chapter20LeechLower](SedenionicHopf/Chapter20LeechLower.lean)
prove the local and global lower bounds in 20.2. Both results take the
sharp Fourier tests as hypotheses. The next revision supplies the upper
estimate and evaluates the Leech shell cardinality.

| Local check | Scope |
|---|---|
| [Dependency build](verification/2026-12-11-concentration/prebuild.txt) and [chapter build](verification/2026-12-11-concentration/build.txt) | All 259 chapter targets, including 18 new modules. |
| [Concentration](verification/2026-12-11-concentration/Concentration.txt) and [lattice](verification/2026-12-11-concentration/Kissing.txt) audits | 34 and 36 declarations respectively. |
| [Slope](verification/2026-12-11-concentration/Slope.txt) and [window](verification/2026-12-11-concentration/WindowDerivative.txt) audits | 13 and 54 declarations including four additions. |
| [Source coverage](verification/2026-12-11-concentration/coverage.txt) | All 1,648 chapter declarations occur exactly once across 21 audits. |
| [Joint axiom check](verification/2026-12-11-concentration/joint.txt) | Only `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-11-concentration/gram.txt) | Passed. |

## Theorem 20.11 checked on 10 December 2026

The [verification record](verification/2026-12-10-slope/manifest.json)
extends [PR 14](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/14)
at [61c12196](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/61c12196e6a021333131b5f73108e919023afb7b).

[Chapter20WindowDerivative](SedenionicHopf/Chapter20WindowDerivative.lean)
proves equation `windowder33` and its version with any fixed polynomial
saving in the additive error. [Chapter20Slope](SedenionicHopf/Chapter20Slope.lean)
proves both the local and global conclusions of Theorem 20.11.
The global proof takes the infimum over all entire holomorphic maps,
including maps with an infinite lower limit. A constant map gives a
finite upper bound on the cost in every positive target dimension.

| Local check | Verified scope |
|---|---|
| [Lake build](verification/2026-12-10-slope/build.txt) | All 241 chapter targets with the pinned toolchain and dependencies. Lake built 17 new modules and reused unchanged objects for the parent. No warnings. |
| [Individual audit](verification/2026-12-10-slope/WindowDerivative.txt) | All 51 new declarations passed the source-matched check. |
| [Source coverage](verification/2026-12-10-slope/coverage.txt) | The 19 chapter audits select all 1,574 public declarations exactly once. |
| [Joint axiom check](verification/2026-12-10-slope/joint.txt) | The full chapter selection depends only on `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-10-slope/gram.txt) | Passed. |

To repeat these checks after fetching the pinned dependencies, run

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
lake env lean AuditChapter20WindowDerivative.lean > WindowDerivative.log
python3 scripts/check_axioms.py --source AuditChapter20WindowDerivative.lean WindowDerivative.log
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
python3 scripts/check_multiplication_gram.py
```

The full repository workflow separately builds the root library and checks
every audit. The counts below describe earlier snapshots.

## Shell cost and slope energy checked on 10 December 2026

The [verification record](verification/2026-12-10-shell/manifest.json)
extends [PR 13](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/13)
at [c675bc0f](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/c675bc0f16a324333ab0b8e29565b797f7584fbe).
That parent passed its [full pull request workflow](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48635159170).

[Chapter20Shell](SedenionicHopf/Chapter20Shell.lean) proves Lemma 20.10 for
the original radial weight and gives a separate application to all three
local hypotheses of 20.8. [Chapter20CenteredEnergy](SedenionicHopf/Chapter20CenteredEnergy.lean)
gives the spectral lower bound for 20.11 at the Gaussian center of the original
map. At that stage the window derivative inequality and the resulting metric
estimates were still open.

| Local check | Verified scope |
|---|---|
| Lean 4.19.0 and pinned Mathlib | 19 new modules across three builds, all 224 chapter targets in the final run, no warnings |
| [Shell cost audit](verification/2026-12-10-shell/ShellCost.txt) | 48 declarations including the two statements of 20.10 |
| [Slope audit](verification/2026-12-10-shell/Slope.txt) | 12 declarations, including the multiplier, annular energy and centered map estimates |
| [Combined imports](verification/2026-12-10-shell/combined.txt) | 38 selections, including all nine completed results |
| [Coverage](verification/2026-12-10-shell/coverage.txt) and [joint axiom check](verification/2026-12-10-shell/joint.txt) | 1,523 selections without repetition in 18 chapter audits. The axiom union consists of `propext`, `Classical.choice` and `Quot.sound`. |
| [Integer multiplication and Gram checks](verification/2026-12-10-shell/gram.txt) | Passed |

To reproduce the chapter checks with the pinned dependencies, run

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
for name in ShellCost Slope; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log"
  python3 scripts/check_axioms.py --source "$file" "$file.log"
done
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
python3 scripts/check_multiplication_gram.py
```

The complete repository workflow runs separately on GitHub Actions.
Earlier entries record the status at their respective commits.

## Gaussian localization checked on 10 December 2026

This [verification record](verification/2026-12-10-window/manifest.json)
extends [PR 12](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/12)
at [b1328bf1](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/b1328bf1c4ef22a339654eaa4da6ca3ca7286fff).
That parent passed both the [push](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48618610041)
and [pull request](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48618672880) checks.

The new proof covers the two unnumbered localization arguments and
`eq:linear33`. The same lift satisfies the approximation estimate,
the two error estimates and the improved deconvolution bound.
At that stage 20.10 was partial and the scalar-part and shell estimates
were still open.

| Local check | Verified scope |
|---|---|
| Lean 4.19.0 and pinned Mathlib | 22 new modules built across two runs. All 205 chapter targets included in the final run. No warnings. |
| [Window audit](verification/2026-12-10-window/Window.txt) | 71 selections, including the center conditions, integral, linearization and dimension-dependent theorem |
| [Shell audit](verification/2026-12-10-window/Shell.txt) | 49 selections including convolution, Plancherel, normalized moments and low-frequency mass |
| [Combined imports](verification/2026-12-10-window/combined.txt) | 29 selections including the eight completed results and twelve new checks |
| [Coverage](verification/2026-12-10-window/coverage.txt) and [joint axiom check](verification/2026-12-10-window/joint.txt) | 1,463 selections without repetition across 16 chapter audits. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| [Integer multiplication and Gram checks](verification/2026-12-10-window/gram.txt) | Passed |

The local scope is Chapter 20. The [full workflow](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml)
runs the separate repository-wide checks. To reproduce the new chapter checks
with the pinned dependencies, use the commands below.

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
for name in Window Shell; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log"
  python3 scripts/check_axioms.py --source "$file" "$file.log"
done
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
python3 scripts/check_multiplication_gram.py
```

The following entries preserve historical snapshots and the counts at those stages.

## Local reduction checked on 10 December 2026

The [local records](verification/2026-12-10-local/manifest.json) correspond to the extension of [PR 11](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/11) at [0498c840](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/0498c8402d2f5fc49a99414e9e956ae57608b73b).
The proof works on the prescribed open ball. It constructs the local lift, proves a weighted monotonicity formula and obtains the derivative bound from the integrated trace error. The final theorem includes the three alternatives in the manuscript. Its more general real-scale version quantifies over all target dimensions independently of the scale.

| Local check | Scope |
|---|---|
| Lean 4.19.0 with pinned Mathlib | 16 new modules, two generalized modules and their downstream dependencies, with a final build covering all 183 chapter targets |
| `AuditChapter20Local.lean` | 47 public declarations, including `Chapter20LocalReduction.lemma_20_8` and `uniform` |
| `AuditChapter20Exact.lean` | 16 declarations, including the three new interpolation helpers and the original exact-rate lift in 20.3 |
| Common imports | 17 selections including all eight completed results |
| Source coverage and joint axiom check | 1,343 declarations in 183 modules with each name selected once across the 14 chapter audits |
| Independent multiplication and Gram check | Passed |

Both targeted audits and the combined import check passed the exact-name and axiom checks. A [separate Lean traversal](verification/2026-12-10-local/check_joint.py) checked the union of all selected Chapter 20 dependencies in one environment. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. At that stage the repository contained 221 source modules and 35 audits with 1,729 records for 1,676 distinct selections. The complete integration check is a separate [GitHub Actions workflow](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml).

To repeat these chapter checks with the pinned dependencies, run

```bash
set -e
lake build $(python3 -B -c 'import scripts.check_chapter20_coverage as c; print(*(f"SedenionicHopf.{m}" for ms in c.GROUPS.values() for m in ms))')
for name in Local Exact; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log"
  python3 scripts/check_axioms.py --source "$file" "$file.log"
done
python3 scripts/check_chapter20_coverage.py
python3 verification/2026-12-10-local/check_joint.py
python3 scripts/check_multiplication_gram.py
```

The following entries preserve historical snapshots and the counts at those stages.

## Periodic competitors checked on 10 December 2026

The [parent commit](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/1b7859ebde7f9fb87c3e5f00280d0be2378e5410) passed the [full pull-request workflow for PR 10](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48602727009). Its [separate push workflow](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48602597375) failed while downloading the Mathlib cache before the project build. The following checks concern the new sources. The [local evidence](verification/2026-12-10-theta/manifest.json) includes the toolchain, logs, audit selections and checksums.

| Local check | Scope |
|---|---|
| Lean 4.19.0 and pinned Mathlib | 42 newly compiled modules, followed by a successful build covering all 167 chapter targets |
| `AuditChapter20Theta.lean` | 139 declarations, including the periodic mean, theta curves, parity expansion and `proposition_20_7` |
| `AuditChapter20Lattice.lean` | 102 declarations, including the kernel decomposition, periodic maps and general lattice estimate |
| `AuditChapter20LatticeExamples.lean` | 48 declarations, including the two explicit bases, `proposition_20_6`, `lower_limits` and `theorem_20_1_of_tests` |
| Combined imports | 13 selections across the old and new proofs, including all seven completed results |
| Chapter 20 source coverage | 1,293 public declarations in 167 modules, each selected exactly once in the 13 chapter audits |
| Independent integer multiplication and Gram check | Passed |

The three new audits cover 289 declarations. They and the combined import check passed the exact-name check and used only `propext`, `Classical.choice` and `Quot.sound`. At that stage the project had 205 source modules and 34 audits, with 1,679 records for 1,626 distinct selections. The full root build and all audits run separately in [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml).

To repeat the targeted checks with the pinned dependencies, run

```bash
set -e
lake build SedenionicHopf.PolarizedCompetitors SedenionicHopf.Chapter20SharpRates
for name in Theta Lattice LatticeExamples; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log"
  python3 scripts/check_axioms.py --source "$file" "$file.log"
done
python3 scripts/check_chapter20_coverage.py
python3 scripts/check_multiplication_gram.py
```

## Growing separation and Fourier transfer checked on 10 December 2026

The new work extends the [PR 9 head](https://github.com/Dis113/Sedenionic-Hopf-Lean4/commit/d099ef722ce72e4b933e6b9a9a3af896403289ef), whose [branch](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48595618859) and [pull-request](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48595693530) verification passed. The [local evidence](verification/2026-12-10-transfer/manifest.json) contains the build log, audit records, pinned revisions, source hashes and the coverage check.

| Check | Scope |
|---|---|
| Lean 4.19.0 and pinned Mathlib | All 125 Chapter 20 targets, including a fresh build of 18 new modules |
| `AuditChapter20Polarization.lean` | 25 public declarations, including `lemma_20_4` |
| `AuditChapter20Transfer.lean` | 61 public declarations, including `theorem_20_5`, the global all-dimension bound and the conditional reduction for 20.1 |
| `AuditChapter20Integral.lean` | 53 public declarations, rerun after the explanatory comment in `LocalFourierObstruction` changed |
| Combined imports | Seven selected results from the old and new proof chains checked together |
| Chapter 20 coverage | 1,004 declarations in 125 modules, each selected once |
| Independent integer Gram check | Passed |

The three affected audits cover 139 records. Their exact-name and axiom checks passed with only `propext`, `Classical.choice` and `Quot.sound`. The combined import check repeats seven selections. At that stage the full project had **163 source modules and 31 audits**, with **1,390 printed records for 1,337 distinct selections**. These inventory totals include the 53 historical repetitions. The full root build and all audits are separate integration checks run by [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml).

The targeted checks can be repeated with the pinned toolchain and Mathlib cache.

```bash
set -e
lake build SedenionicHopf.Chapter20CapacityBounds SedenionicHopf.SharpRateReduction
for name in Polarization Transfer Integral; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log"
  python3 scripts/check_axioms.py --source "$file" "$file.log"
done
python3 scripts/check_chapter20_coverage.py
```

## Exact lift and matrix mass checked on 10 December 2026

The extension of [PR 8](https://github.com/Dis113/Sedenionic-Hopf-Lean4/pull/8) adds 11 modules. The existing midpoint change of variables is now public and included in the Gaussian audit. The source selection totals **1,251 distinct declarations and 1,304 printed records across 29 audits**, from **145 source modules**. The historical combined `Audit.lean` accounts for 53 repeated records.

| Check | Local result |
|---|---|
| Chapter 20 build | All 107 chapter targets, including a fresh build of the 11 new modules |
| `AuditChapter20Exact.lean` | 13 declarations, including `lemma_20_3_exact` and `lemma_20_3` |
| `AuditChapter20Mass.lean` | 25 declarations, including `corollary_20_9a_complex` |
| `AuditChapter20Gaussian.lean` | 161 declarations, including the midpoint identity |
| Chapter 20 source coverage | 918 public declarations in 107 modules, each selected once |
| Independent multiplication check | Passed |

The three local Lean audits checked 199 records against their exact source lists. All dependencies were within `propext`, `Classical.choice` and `Quot.sound`. The [evidence package](verification/2026-12-10-chapter20-v415/manifest.json) records the scope, hashes and logs. The full repository build and all 29 audits are separate checks in [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml).

To repeat the targeted checks after fetching the pinned dependencies and Mathlib cache, run

```bash
lake build SedenionicHopf.Chapter20ExactLift SedenionicHopf.Chapter20MatrixMass
for name in Exact Mass Gaussian; do
  file="AuditChapter20$name.lean"
  lake env lean "$file" > "$file.log" && python3 scripts/check_axioms.py --source "$file" "$file.log" || exit 1
done
python3 scripts/check_chapter20_coverage.py
```

The remaining entries record earlier snapshots. The [lift-and-mean package](verification/2026-12-10-lift-and-mean/manifest.json) retains the initial analytic lift, fixed-order interpolation proof and parent verification records.

## Initial analytic lift and mean deficit checked on 10 December 2026 (Europe/Warsaw)

`Chapter20NearlyFlatLift.lemma_20_3_main` has the manuscript's main quantifier order:

```text
for every n >= 1 and 0 < a < b,
  there exists d0 >= 1 such that, for every d >= d0 and every f,
    actual local holomorphicity and Fubini--Study contractivity,
    and mean(1 - e_f) on B(0, 10*sqrt(n)*Q^2) <= exp(-b*Q),
  imply a nonzero holomorphic lift G of f on B(0,Q^2) with
    abs(log(norm(G(z))^2) - pi*norm(z)^2) <= exp(-a*Q),
where Q = d^(1/n).
```

The source is the existing complex Euclidean space, with its Borel structure and canonical real Lebesgue measure. `ProjectiveMetric.projectiveDeficit` is defined from an actual local normalized projection before any global lift is available. Its equality with `1 - energyDensity F` in every local nonzero holomorphic representative is proved. `HasContractiveMetricAt` contains only the original local representative and its actual directional metric inequality. The final theorem does not assume a global lift, pointwise deficit, Taylor bound, solved Dolbeault equation, or output approximation.

### Uniform mean-to-pointwise construction

The actual orthogonal projector of the projective line has Lipschitz bound `2*sqrt(pi)` under contractivity. It supplies a centered affine chart `e+g` with `norm(g) <= 1/2` on the fixed radius `rho = 1/(16*sqrt(pi))`, independently of the target dimension. Actual Cauchy differentiation gives `norm(Dg) <= 2/rho` on the inner half ball. A reflected Hilbert pairing polarizes the actual rational Gram expression; its denominator stays above `3/4`. On complexified real lines of radius `rho/4`, the energy deficit has an actual holomorphic extension bounded by `M = 1 + 8*(2/rho)^2/pi`.

Uniqueness of the restricted real power series identifies its Taylor polynomial with the Cauchy polynomial on each line. Thus the literal real Fréchet series has remainder

```text
norm(delta(x+h) - p.partialSum k h)
  <= (2*M*(rho/4)^(-k))*norm(h)^k,   norm(h) <= rho/8.
```

Finite-dimensional polynomial norm equivalence, actual translation/dilation of Haar measure, and nonnegativity compare this remainder with the original mean. The proof chooses a single sufficiently high Taylor order `k` depending on the source dimension and the desired strict rate loss. A shrinking radius `exp(-beta*Q)` then yields `delta <= exp(-c*Q)` on the inner half of the mean ball, including the closed polydisk of coordinate radius `3*Q^2`, for every fixed `0 < c < b`. The natural dimension threshold is chosen before the map and its target dimension. No quantitative growth bound for the polynomial norm-equivalence constant is assumed.

### Constructed initial analytic homogeneous lift

A finite product of actual orthogonal projectors along radial sample points gives a smooth nonzero frame on a sufficiently large ball. Its explicit scalar form is `inner(S,dbar S)/norm(S)^2`. Comparison with genuine local holomorphic representatives proves both `dbar S = alpha*S` and closedness of `alpha`, using actual Hessian symmetry.

The explicit radial Cauchy--Green operator is a pair of ordinary compact interval integrals. Differentiation under those integrals, radial and tangential fundamental theorems, and the actual circle normalization prove `dbar(T alpha) = alpha`. Joint smoothness and commutation in independent parameters are proved for this same literal operator. Finite elimination of the coordinate components solves the form on a smaller mixed polydisk. The exponential gauge `exp(-u)*S` is nonzero and complex differentiable.

A separate multivariate Cauchy proof supplies the genuine finite-dimensional implication from complex differentiability to actual analytic Fréchet series. Consequently `GlobalProjectiveLift.exists_analytic_lift_on_euclideanClosedPolydisk` returns an analytic nonzero lift on an open neighborhood of any prescribed closed coordinate polydisk, directly from the original projective hypothesis. Coordinate transport preserves the original Euclidean metric assumptions.

The final theorem chooses `c=(a+b)/2`, applies the proved mean estimate at `c`, constructs the initial lift around the closed polydisk of radius `2*Q^2`, and uses the preceding actual Gaussian gauge. Its remaining factor `16*pi*n^2*(2^n-1)*Q^4` is absorbed into `exp(-(c-a)*Q)` by the already proved exponential limit.

### Scope and local verification

The fixed-order argument gave the main exponential conclusion for every `0<a<b`. The degree-dependent proof above completes the additional estimate in 20.3. The capacity, compactness and theta statements remain separate.

The complete new import closure passes `lake build SedenionicHopf.Chapter20NearlyFlatLift` with exit 0 and no new warnings. The exhaustive `AuditChapter20LiftMean.lean` run and its exact-source checker both exited 0, accepting all 259 declarations. The new source-coverage gate handles shared namespaces explicitly and selects every public non-abbreviation declaration exactly once. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted by the axiom checker; private proof dependencies are included transitively. No new axiom or admitted proof is used.

### Complete parent integration

The preceding Cauchy-gauge head is `3132bba07d6308bf5fddc85863e3e25c67d4935f`, with tree `73e53a5d57012e4130de11d46f6ef029d70785c4`. Its complete [push run 48451179001, job 148827487104](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48451179001/job/148827487104) and [PR run 48451188657, job 148827521175](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48451188657/job/148827521175) passed. Their full downloaded logs were checked against the exact declaration multisets and source hashes.

Each parent job completed **94 successful builds (93 modules plus root), 26 audits, 1006 records, 953 distinct declarations and 127 source-hash checks**, with clean checkouts and the pinned Lean 4.19.0 / Mathlib revision. The PR merge-check commit `b926c82c984203ad53eb4890824e575622eb7f8f` has the same tree as the head. All **119 parent module and audit sources remain byte-identical**. The current workflow adds the new modules and audit to this complete gate; no new complete local rebuild of the historical spectral modules is claimed.

## Earlier pointwise-gauge checkpoint checked on 10 December 2026 (Europe/Warsaw)

`Chapter20PointwiseGauge.exists_controlled_lift_of_pointwise_deficit`
constructs the controlled nonzero holomorphic lift from a supplied
analytic nonzero homogeneous lift on an open neighborhood of the
closed polydisk of radius `2*R`, with `n >= 1`, `R > 0`, and
`epsilon >= 0`. Its metric assumptions are the actual directional
Fubini--Study contractivity and the normalized pointwise energy deficit
`1 - energyDensity F x <= epsilon`. The conclusion is an actual
holomorphic `G` on the Euclidean ball of radius `R`, with actual
`Projectivization.mk` equality to `F` and

$$
\left|\log\|G(z)\|^2-\pi\|z\|^2\right|
\le 16\pi n^2(2^n-1)R^2\varepsilon.
$$

The proof has no assumed output approximation or holomorphic covector.
It forms the Wirtinger covector from the real Fréchet derivative and
the mixed complex Hessian from the real second derivative. The metric
identity and a Hermitian trace estimate give the coordinate Hessian
bound `eta = 2*pi*n^2*epsilon`, uniformly in the target dimension.
The coordinate antiholomorphic derivative is proved to be this actual
Hessian. Covector values retain the operator norm of the original
Euclidean source throughout the coordinate presentation.

The fixed-circle Cauchy estimate holds at every interior point:
`norm(P_R f(z)-f(z)) <= 2*R*epsilon`. The finite recursive projection
on the polydisk of radius `2*R` has error at most
`4*R*(2^n-1)*eta` on the inner polydisk. Joint complex `C^1`
regularity of the actual projection follows from continuous boundary
data and differentiation of its parameter integrals. The actual radial
gauge then has log-norm error at most `8*(2^n-1)*R^2*eta`.
No closedness condition on the projected covector field is assumed.

`Chapter20ExponentialGauge.exists_uniform_dimension_threshold` proves
the final uniform asymptotic implication. For `C >= 0`, real `s`, and
`a < b`, it chooses `d0 >= 1` from `n, C, s, a, b`, before the
domain or lift is quantified. For every `d >= d0`, put `Q = d^(1/n)`
and `R = Q^2`. Every eligible lift into `EuclideanSpace ℂ (Fin d)`
with pointwise deficit at most `C*Q^s*exp(-b*Q)` admits the constructed
Gaussian normalization with error at most `exp(-a*Q)` on that ball.
The proof uses the actual polynomial-exponential limit to absorb
`16*pi*n^2*(2^n-1)*C*Q^(s+4)`; no eventual inequality is assumed.

All **15 new modules** and their import closure passed
`lake build SedenionicHopf.Chapter20ExponentialGauge`, with exit code
zero and no warnings in the final combined build. The exhaustive
`AuditChapter20Cauchy.lean` run also exited zero. Its checker accepted
exactly **107 public declarations**, with only `propext`,
`Classical.choice`, and `Quot.sound` allowed. The five Chapter 20
audits cover **620 declarations in 55 modules**: 163 Fourier, 53
integral, 160 Gaussian, 137 holomorphic, and 107 Cauchy-gauge.
The [six-file evidence package](verification/2026-12-10-cauchy-gauge/manifest.json)
contains the full new audit and combined-target build logs, all 15
compiled-module hashes, and the 127 source/configuration/script hashes.
One local elaboration-heartbeat allowance for the finite analyticity
induction changes compilation resources only.

At this earlier checkpoint, the remaining prerequisites were the uniform
mean-to-pointwise estimate and the initial analytic nonzero lift. The
lift-and-mean continuation above now proves both prerequisites and the
main conclusion of 20.3. The later quantitative argument also preserves the input exponential rate.
The [complete result map](docs/CHAPTER20_FORMALIZATION.md) preserves
the scope of all other numbered obligations.

### Complete parent integration for the Cauchy-gauge continuation

[Push run 48442714636, job 148798315328](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48442714636/job/148798315328)
and [PR run 48442728595, job 148798364641](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48442728595/job/148798364641)
both passed for the preceding holomorphic-gauge continuation at head
`baf6f7ce84f8290bf4a3f73349a42eda40e59f7c`. Both complete logs were
checked against the precise global and per-audit declaration multisets:
**79 successful build stages (78 modules plus root), 25 audits,
899 records, 846 distinct selected declarations, and 111 source-hash
checks**. They also record the pinned Lean and Mathlib revisions and
clean checkouts. The PR merge commit
`85d145d9dda5080f573fdb1109dda60b1eacdf9c` has exactly the head tree
`555c5717aff71f260327c87d82795d131c1e7290`.

All **103 parent module and audit sources are byte-identical** to that
head. The [parent receipt](verification/2026-12-10-cauchy-gauge/parent-ci.json)
and [log excerpt](verification/2026-12-10-cauchy-gauge/parent-ci-excerpt.txt)
preserve the inspected results. No new complete local root rebuild is
claimed. The committed receipt is a prepublication snapshot; full
integration of the new published commit is a separate GitHub Actions
gate, whose completed results are recorded in the continuation PR.

## Holomorphic gauge and exact-flat obstruction checked on 10 December 2026 (Europe/Warsaw)

`Chapter20HolomorphicGauge.no_flat_projective_map_on_ball` excludes an
everywhere Euclidean flat Fubini--Study metric for an actual map from
any positive-radius ball in `EuclideanSpace ℂ (Fin n)`, `n >= 1`, to
`Projectivization ℂ (EuclideanSpace ℂ (Fin d))`, for finite `d`.
Holomorphicity is expressed by nonzero local holomorphic lifts and is
proved equivalent to a representative normalized by one fixed complex
linear functional. The metric is constructed from actual derivatives
and proved independent of the local representative. The final theorem
uses only a lift near the origin and shrinks its domain; it does not
assume a global lift on the source ball.

The proof derives the actual Laplacian of `log(norm(F)^2)`, with the
normalization `metricDensity = laplacian(potential F)/(4*pi)`. If the
metric were flat, `log(norm(F)^2) - pi*norm(z)^2` would be harmonic on
each source line. Its Wirtinger derivative is proved holomorphic using
real second derivatives and the harmonic equation. A literal radial
integral constructs `H` with `v = v(0) + 2*re(H)`. The explicit nonzero
scalar `exp(-v(0)/2-H)` preserves the projective map and gives the
Gaussian diagonal norm identity. Holomorphic polarization then derives
the off-diagonal exponential kernel identity on a smaller disk. The
previous infinite-rank theorem supplies the contradiction. The final
corollary `exists_nonflat_projective_point` assumes local holomorphicity
and produces an actual point of failure of flatness.

The same continuation also proves a quantitative radial-gauge estimate
from an explicit holomorphic covector field and a bound on the actual
real derivative defect. The output log-norm error is at most
`epsilon * norm(z)`. Separately, the literal circle-integral Cauchy
projection is proved holomorphic, norm-bounded, and reproducing on
holomorphic inputs. For an actual `C^1` input near the closed disk with
`norm(barDerivative f) <= epsilon`, the central error is proved to be

$$
\|P_Rf(0)-f(0)\|\le 2R\varepsilon.
$$

This estimate is derived by Green's formula on an annulus and passage
to the small-circle limit. It is a statement at the center of the
fixed projection circle. The later Cauchy-gauge continuation above
proves the bound at every interior point of the same fixed circle.

All **13 new modules** and their import closure passed
`lake build SedenionicHopf.Chapter20HolomorphicGauge`, without warnings.
`AuditChapter20Holomorphic.lean` prints exactly **137 public declarations**;
its exhaustive audit passed `scripts/check_axioms.py --source` with
only `propext`, `Classical.choice`, and `Quot.sound` allowed. Every
explicitly written public definition and theorem is selected exactly
once, including the dotted local-chart method name. Private proof
dependencies are covered transitively. No admitted proof or additional
axiom is used. One local elaboration-heartbeat allowance in the Green
identity proof affects compilation resources only.

At that checkpoint, four Chapter 20 audits covered **513 declarations in 40 modules**:
163 Fourier, 53 integral, 160 Gaussian, and 137 holomorphic. The
[new evidence package](verification/2026-12-10-holomorphic-gauge/manifest.json)
contains the full new audit and combined-target build logs, all 13
compiled-module hashes, and **111 source/configuration/script hashes**.
The UTC timestamp and local Europe/Warsaw date are recorded separately.

The later Cauchy-gauge and lift-and-mean continuations close the
fixed-circle interior estimate, finite polydisk iteration, actual
metric-to-Hessian bridge, holomorphic covector approximation, initial
analytic lift and uniform mean-to-pointwise passage. The main conclusion
of 20.3 was proved at that stage. The exact-rate argument is recorded above. The exact-flat obstruction does not by
itself prove a uniform capacity gap, compactness, or attainment. The
local-chart model is not a formalization of a global projective-manifold
two-form API. See the [complete result map](docs/CHAPTER20_FORMALIZATION.md).

### Complete parent integration for the holomorphic continuation

[Run 48431452845, job 148758858913](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431452845/job/148758858913)
passed for commit `cf8b418a33bb48fdf7fff40fd4f405ffa0505933`. Its inspected
full log records **66 successful build stages (65 modules plus the root),
24 audits, 762 records, 709 distinct selected declarations, and 97
source-hash checks**. The corresponding
[PR run 48431464842, job 148758898845](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431464842/job/148758898845)
also passed. Its tested merge commit
`135f4811e46c885601c7c6a5dc59a9704580eb1f` had the same tree
`a4967a2b3cf07170db9b44600e71b9167197309d` as the branch head.

All **65 parent module sources and 24 parent audit sources are unchanged**.
The [parent receipt](verification/2026-12-10-holomorphic-gauge/parent-ci.json)
and [log excerpt](verification/2026-12-10-holomorphic-gauge/parent-ci-excerpt.txt)
preserve that evidence. No fresh complete local rebuild of the expensive
older spectral modules was claimed at that checkpoint. The holomorphic
continuation subsequently passed both complete workflows recorded in
the preceding section, covering all 846 selected declarations.

## Complete Lemma 20.9 checked on 10 December 2026 (Europe/Warsaw)

The full Gaussian correlation lemma is now proved for the literal Bargmann
integral in `Chapter20GaussianCorrelation.lemma_20_9`, with its concrete
standard complex Euclidean specialization `lemma_20_9_complex`. The
source is `BargmannLift.lift`, an actual Lebesgue integral over `ball 0 T`
of `exp(pi*h(z,w)) G(w) exp(-pi*norm(w)^2)`.

The final hypotheses concern coordinatewise integrable input on the ball,
`T >= 0`, `lambda > 0`, and real source dimension `2*n`. Both exact
correlation identities and the sharp inequality

$$
\int |D(\xi)|^2\,d\xi
\le\lambda^n\left(\int b(x)\,dx\right)^2
$$

are conclusions. The required integrability of the actual output density,
Fourier transforms, and `norm(D)^2` is derived. The first Fourier identity
is not an assumption of the final result. The second identity has a
version with the literal complex `Matrix.trace` of the constructed
weighted outer products, and the concrete source uses `Jz = i*z`, its
existing Euclidean norm and its natural Borel measure.

The contextual final `O(Vwindow^2)` is completed by
`window_deconvolved_norm_sq_integral_le`: for the actual Euclidean input
bound `norm(G(w))*exp(-pi*norm(w)^2/2) <= M` almost everywhere on the
input ball, `M >= 0`, `S >= 1`, `lambda = 1 + (S^2)^(-1)` and
`Vwindow = (S^2/2)^n`, the bound is explicitly

$$
\int |D|^2\le128^n M^4 V_{\mathrm{window}}^2.
$$

This constant is independent of the target dimension `d`, input radius
`T`, and window scale `S`. The proof uses the norm of one actual
Euclidean-vector Bochner integral, so no sum of coordinate estimates
introduces a hidden factor of `d`.

All **13 new modules** and their complete import closure passed
`lake build SedenionicHopf.Chapter20GaussianCorrelation`, without warnings.
`AuditChapter20Gaussian.lean` then printed exactly **160 declarations**;
`scripts/check_axioms.py --source` accepted every record, with only
`propext`, `Classical.choice`, and `Quot.sound` allowed. The selection
includes all explicitly written public definitions and theorems plus the
complex-structure type, constructor, and its two projections. Private
proof dependencies are checked transitively. No admitted proof or
additional axiom is used.

At that checkpoint, the Chapter 20 coverage gate checked **376 declarations in 27 modules**:
163 in the Fourier audit, 53 in the integral audit, and 160 in the new
Gaussian audit. The new [evidence package](verification/2026-12-10-gaussian-correlation/manifest.json)
contains the complete new audit log, combined-target build log, all 13
compiled-module hashes, and **97 exact source/configuration/script hashes**.
The local check date is 10 December in Europe/Warsaw; the UTC timestamp
is recorded separately in the manifest.

At the Gaussian-correlation checkpoint, Lemma 20.9 was the first complete result.
At that stage the unproved steps included the local reduction in 20.8, the
approximation of `G` by `F`, and the window linearization. Other open work included
the projective capacity, theta, advanced moment, or compact-source
results. The [full result map](docs/CHAPTER20_FORMALIZATION.md) makes these
boundaries explicit.

### Complete parent integration for the Gaussian continuation

[Run 48416471554, job 148705804235](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48416471554/job/148705804235)
passed for commit `ff65d4ae85450abc3eedee45e441733998abee6c`. Its full log
records **53 successful build stages (52 modules plus the root), 23 audits,
602 records, 549 distinct selected declarations, and 83 source-hash checks**.
The corresponding [PR run 48416909862](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48416909862)
also passed; its tested merge tree was identical to the head tree.

All **52 parent module sources and 23 parent audit sources are unchanged**.
The [parent receipt](verification/2026-12-10-gaussian-correlation/parent-ci.json)
and [log excerpt](verification/2026-12-10-gaussian-correlation/parent-ci-excerpt.txt)
preserve that evidence. No fresh complete local rebuild of the expensive
older spectral modules was claimed at that checkpoint. The Gaussian
continuation subsequently passed the complete branch and PR workflows
recorded in the preceding section, covering all 709 selected declarations.

## Chapter 20 foundations checked on 9 December 2026

All fourteen new modules compile with Lean 4.19.0 and the pinned Mathlib.
The combined build of `ExponentialKernel`, `LocalFourierObstruction`, and
`GaussianFourierCertificate` covers the complete import closure of the
extension. Both exhaustive audits passed:

| Audit | Public definitions, instances, and theorems | Result |
|---|---:|---|
| `AuditChapter20Fourier.lean` | 163 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| `AuditChapter20Integral.lean` | 53 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| **Total** | **216** | **Every public non-abbreviation declaration in the fourteen modules is selected exactly once.** |

The new source-coverage gate `scripts/check_chapter20_coverage.py` checks
this exact selection and rejects admitted-proof or additional-axiom
commands after removing Lean comments. The ordinary axiom checker
independently checks the compiler's transitive axiom reports. The evidence
package contains all 216 records, hashes of all fourteen compiled modules,
and **83 source/configuration/script hashes**.

The mathematical deliverables are the local infinite-rank obstruction for
the polarized exponential kernel; actual Fourier inversion and Fubini
identities and positivity; the scalar/traceless matrix-integral identity;
actual normalized homogeneous projectors; the double-integral identity
for intersecting Euclidean balls; the explicit first-moment boundary
error; Gaussian-overlap integration; and a uniform local-to-large-ball
averaging theorem with the correct order of center quantifiers.

`LocalFourierObstruction.quantitative_fourier_obstruction` assembles these
into

$$
\frac{R^m}{d}\left(\widehat a(0)-\frac{mR}{T}M_1(a)\right)
\le a(0)\left(1+\varepsilon |B_R|\right).
$$

It uses the actual Euclidean measure, actual complex coordinate field,
actual normalized projectors, and literal Fourier transform. Its
Gaussian-overlap hypothesis remains explicit. The subsequent proof of 20.5 discharges it using the exact-rate lift, polarization and a quantitative separation estimate.

`GaussianFourierCertificate.exists_elementary_certificate` supplies the
actual admissible Schwartz witness `(1-‖x‖²) exp(-(n+1)‖x‖²)` in real
dimension `2*n`, including all derivative/decay bounds, the literal Fourier
formula, signs, values at zero, and exact exponent
`B = (n+1)^(1+1/n)/2`. This completes the unnumbered elementary-test
calculation following 20.5. This foundation snapshot alone did not close a
full numbered Chapter 20 result. The Gaussian continuation above now closes
20.9. See the [full scope and dependency map](docs/CHAPTER20_FORMALIZATION.md).

### Complete parent integration confirmed

[Run 48384717949, job 148591928619](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48384717949/job/148591928619)
passed for commit `4f1bfce9ca6ace2b8e0744def1ef02744d9e53d2`. Its full log
records the complete root-library build, all **21 audits / 386 records /
333 distinct declarations**, and all **66 source-hash checks**. The
[PR integration run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48384774976)
also passed.

All 38 parent module sources and 21 parent audit sources are byte-identical
to that commit. The [receipt](verification/2026-12-09-chapter20/parent-ci.json)
records their hashes, the full parent-log hash, and the inspected run;
the [excerpt](verification/2026-12-09-chapter20/parent-ci-excerpt.txt)
preserves its build, audit, and source-hash results. The new extension's
complete published-commit integration is tracked by the repository
workflow. No complete local rebuild of the older expensive spectral
modules is claimed by this extension's local receipt.

## Fiber topology checked on 9 December 2026

The six new modules compile with Lean 4.19.0 and the pinned Mathlib. The combined local build of `SedenionicHopf.FiberProjective` and `SedenionicHopf.CriticalLocus` covers their complete import closures, including every new topology module and the actual derivative module. Both exact-coverage audits passed:

| Audit | New public definitions, instances, and theorems | Result |
|---|---:|---|
| `AuditFiberGeometry.lean` | 56 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| `AuditFiberClassification.lean` | 23 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| **Total** | **79** | **Every public non-abbreviation declaration in the six modules is listed exactly once.** |

The audited constructions include the continuous coordinate equivalence, the sphere and quotient homeomorphisms, the antipodal equivalence relation, and the named negation instances. The three final statements give real fibers `S⁰/S⁵/S⁶`, actual tangent derivative ranks `15/10/9`, and sign quotients `point/ℝP⁵/ℝP⁶`. They use the actual observation fiber with its original subspace topology and the quotient topology on its antipodal classes. The Euclidean coordinate norm is proved equal to `sourceSq` before taking any sphere restriction.

The critical-locus construction proves that the actual unit-source rank-loss set is exactly the unit sphere of the fourteen-dimensional plane `a = b = 0`, and is homeomorphic to `S¹³`. This completes the topological obligations of Theorem 3.1 and the first assertion of Corollary 3.2 in v4.13. The remaining critical-image and zero-divisor assertions are separate. See [FIBER_TOPOLOGY_FORMALIZATION.md](docs/FIBER_TOPOLOGY_FORMALIZATION.md) for the construction and statement map.

### Complete parent integration confirmed

[Run 48378725199, job 148570522571](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48378725199/job/148570522571) passed on the push of commit `8739abe700a51d054317720056559359df58c4d3`. Its inspected log records the complete root-library build, all **19 audits / 307 records / 254 distinct selected declarations**, and all **58 source-hash checks**. The corresponding [PR integration run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48378826822) also passed. This confirms full integration of the previous density-face extension.

All 32 parent module sources and 19 parent audit sources remain byte-identical to that commit. The root imports and verification script now include the six topology modules and two new audits. The [parent receipt](verification/2026-12-09-fiber-topology/parent-ci.json) records the unchanged-file hashes and run identifiers; the [log excerpt](verification/2026-12-09-fiber-topology/parent-ci-excerpt.txt) preserves the audit and hash-check results. The new source snapshot is identified by its own hash list. Its complete integration is checked by the workflow for the published continuation commit.

## Density-face extension checked on 9 December 2026

The six new modules compile with the pinned Lean and Mathlib. The complete existing import closure through `DensityFaces` was also built locally. `lake build SedenionicHopf.DensityFaceDimensions` completed successfully, followed by both exact-coverage axiom audits:

| Audit | New public declarations | Result |
|---|---:|---|
| `AuditDensityGeometry.lean` | 34 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| `AuditDensityDimensions.lean` | 27 | Passed; only `propext`, `Classical.choice`, `Quot.sound`. |
| **Total** | **61** | **Every public theorem in the six new modules is listed exactly once.** |

The result concerns the actual affine span in the full complex matrix space, with real scalars. `compatibleStates` imposes positivity, trace one, and the literal 27 observation equations; `compatibleStates_iff_complex_trace` proves their equivalence to the full complex trace equations of the paper. The set is nonempty, `IsExposed`, `Convex`, and `IsExtreme`. Its real affine dimension is **0, 35, 48** in the regular, noncollinear critical, and collinear critical strata. The regular set is exactly the source-projection singleton. The same set and dimension are obtained from any distinct two block labels.

The construction and theorem-to-manuscript mapping are documented in [DENSITY_FACE_FORMALIZATION.md](docs/DENSITY_FACE_FORMALIZATION.md). This completes the geometric and dimension obligations of Theorem 6.2 and the compatible-state part of Corollary 6.3 in v4.13. The differential-rank part of that corollary remains the separately established result of the existing derivative/rank modules.

### Complete baseline CI confirmed

The earlier ledger was written before completion of the full baseline integration. [Run 47273385077, job 144841171722](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47273385077/job/144841171722) subsequently passed at commit `98c0afa345c33b5036807bc1040a06a254b58a38`, finishing on 4 December 2026 at 07:03:48 UTC. Its log records the complete root-library build, all **17 audits / 246 records / 193 distinct selected declarations**, and all **50 source-hash checks**. This run's status, steps, and full log were inspected on 9 December.

All 26 baseline module sources and 17 baseline audit sources remain byte-identical to that commit. The root import file and verification script are extended to include the new modules. The [baseline receipt](verification/2026-12-09/baseline-ci.json) records the unchanged-file hashes and links to the original run; [a log excerpt](verification/2026-12-09/baseline-ci-excerpt.txt) preserves the audit and hash-check results. This baseline evidence does not substitute for the two new audits or a subsequent commit's integration run.

## Pinned successful evidence

| Evidence | Commit | CI result inspected | Distinct declarations |
|---|---|---|---:|
| Baseline | `905a2983ff58fec744b9cdc33c0b657f5077ef5e` | [Run 47241685223](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47241685223): the seven audits listed below passed. | 76 |
| Analytic derivative | `3460446ccf3d086925db8cf2db4a55c1a84ff69b` | [Run 47257399941, job 144788058868](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/job/144788058868): build and analytic audit passed. | 16 |
| Complex density support | `f01594f36266944259ed09cad6d0b8b6f766219f` | [Run 47261648433, job 144802279034](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47261648433/job/144802279034): build and quantum-support audit passed. | 12 |
| Spectral determinants and critical roots | `3460446ccf3d086925db8cf2db4a55c1a84ff69b` | [Run 47257399941, job 144788058680](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/job/144788058680): both spectral targets and all 13 audit records passed. | 13 |
| **Historical CI-verified set** | | **No overlap between these four sets.** | **117** |

These results use Lean **4.19.0**, release commit `6caaee842e94`, and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). The inspected audit logs report only `propext`, `Classical.choice`, and `Quot.sound`. They contain neither `sorryAx` nor project-specific postulated axioms among the dependencies of the selected declarations.

The baseline breaks down as follows:

| Audit | Distinct declarations |
|---|---:|
| `CoreAudit.lean` | 15 |
| `AuditImage.lean` | 6 |
| `AuditWitness.lean` | 11 |
| `AuditDirectional.lean` | 11 |
| `AuditRank.lean` | 10 |
| `AuditFiberPlanes.lean` | 9 |
| `AuditStability.lean` | 14 |
| **Baseline total** | **76** |

Preserved artifacts include the [complex-support diagnostics](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47261648433/artifacts/15807357147) and the [spectral diagnostics](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/artifacts/15806354836). GitHub retention limits can affect artifact availability; the pinned commits, run IDs, and job IDs identify the evidence independently of the current badge.

## Local verification on 4 December 2026

Each of the following six modules compiled successfully. Its audit then passed the strict source-coverage checker, which verified every requested declaration and allowed only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Selected audit declarations | Locally checked scope |
|---|---:|---|
| `WitnessKernels` | 23 | Real kernel unit spheres equal the fibers; all three real and complex pair kernels equal the triple kernel; complex kernel dimensions 1, 6, 7. |
| `FiniteMeasurements` | 7 | Nine coordinate observables per selected block are equivalent to all real directions; finite-data support characterization; actual Clifford projector compression. |
| `MetricWitness` | 9 | Exact metric–witness identity at a unit source for the actual tangent Fréchet derivative of the triple and all three pairs, using the explicit coordinate Euclidean quadratic form. |
| `MultiplicationGram` | 18 | Actual Cayley–Dickson left multiplication, complete Gram identity, associator inversion, oriented bivector and axis recovery, and exact Hilbert–Schmidt secant identity. |
| `DensityUniqueness` | 15 | Source density and support; uniqueness among all complex positive-semidefinite trace-one matrices for regular triple data and for each marked pair. |
| `DensityFaces` | 4 | Each pair's 18 coordinate expectations defines the same complex density-matrix solution set as the full 27, for every unit source, including both critical strata. |
| **Local total** | **76** | **117 historical + 76 local = 193 distinct selected declarations.** |

The [local evidence directory](verification/2026-12-04/local/) preserves the full successful build and axiom-audit output for all six modules. The [manifest](verification/2026-12-04/manifest.json) records per-module declarations, source and audit hashes, compiled-module hashes, log hashes, and audit completion times. The [source hash list](verification/2026-12-04/source-sha256.txt) covers all project and audit Lean sources, build configuration, dependency manifest, and verification scripts. The recorded base commit has uncommitted changes; the hashes identify the checked snapshot precisely.

These are local compilation and axiom-audit results for this source snapshot. They are separate from a complete remote integration run, whose status must be read for the eventual published commit.

### Carrying forward the historical results

The [historical provenance report](verification/2026-12-04/historical-provenance.json) compares each historical audit and the union of its historical and current recursive project import closures. Across 10 audit files, 30 unique audit/project files, and 47 group/file comparisons, it found **zero differences**. The audit selections and import closures agree. `lean-toolchain` and `lakefile.toml` are byte-identical to their historical counterparts; the current dependency manifest and actual Mathlib checkout identify the same Mathlib revision used by the inspected CI jobs.

This earlier comparison establishes source continuity for the historical 117-declaration evidence. The historical and local selected sets are disjoint, and their union is exactly the baseline 193-declaration selection. The complete baseline CI confirmation and the new extension are recorded above.

## Interpretation of the spectral result

The successful spectral job finished its audit on **4 December 2026 at 04:05:01 UTC**. It built `MatrixSpectra` in about 21 minutes, `CriticalGap` in about five seconds, and `TripleNormalForm` in about 24 minutes. The long build was caused by the explicit matrix proofs; it was not a remaining failure of the determinant-rescaling argument.

The overall run also contained failing jobs for other modules. Its overall failure does not invalidate this successful spectral job, and this successful job does not establish that the overall project passed. The spectral source files and their dependencies were unchanged between this evidence commit and `4057725afc1857f45037ac446f94cfe5e383b6c3`.

## What the verified statements establish

### Algebra, image, and fibers

The checked core contains the explicit seven-dimensional cross-product identities, the Hopf norm identity, the order-three source rotation, and equivalence of each marked pair with the full triple. The real source fibers are classified algebraically in the regular and critical strata. `ImageEquations` proves both necessity and sufficiency of its image conditions, including constructive lifts.

`FiberPlanes` identifies critical fibers with the **entire normalized unit spheres** of explicit linear subspaces of real dimension six or seven. `FiberTopology` now turns the real kernel-sphere descriptions in all three strata into actual homeomorphisms with `S⁰`, `S⁵`, and `S⁶`, retaining the original coordinate topology and proving the required Euclidean norm identity. `FiberProjective` identifies the actual sign quotients with a point, `ℝP⁵`, and `ℝP⁶`, using quotient topology and odd homeomorphisms. `CriticalLocus` identifies the rank-loss source locus with `S¹³`. The topology of the global observation image remains a separate obligation.

### Actual derivatives and ranks

`DirectionalKernel` and `JacobianRank` classify the first-variation kernels and compute their dimensions. `AnalyticDerivative` proves that this variation is the Fréchet derivative of the actual observation maps and identifies the tangent hyperplane with the kernel of the actual source norm derivative. Thus the verified ranks **15, 10, 9** apply to the derivative restricted to that tangent hyperplane, for the regular, noncollinear critical, and collinear critical cases, respectively. They apply to the triple and all three pairs.

### Stability and witnesses

The verified stability audit contains the global square-root Hölder completion bounds for all three marked pairs, sharpness against every larger exponent, local sharpness at the collinear pole for pair 01, and the two scalar closing-gap limits.

`MatrixWitness` constructs actual real 16-by-16 Clifford and witness matrices and proves the required involution and complex positive-semidefinite identities. `MatrixBridge` connects their quadratic evaluations to the real secant formulas and zero sets.

### Complex density support

`QuantumSupport.exact_support` covers unit sources, arbitrary complex positive-semidefinite matrices of trace one, and arbitrary selected subsets of the marked blocks. Its compatibility predicate quantifies over all real linear observation directions. The theorem characterizes compatibility by the selected witness annihilating the density matrix; the accompanying range/kernel equivalence gives the support interpretation.

`FiniteMeasurements` reduces the all-direction predicate to the literal nine coordinate observations per selected block, yielding 27 observations for the triple and 18 for a marked pair. Its audit also checks compression by the actual Clifford projector.

`WitnessKernels` identifies the real unit kernel spheres with the complete fibers and proves that all three pair kernels equal the triple kernel over both real and complex scalars. Its complex kernel dimensions are **1, 6, 7**, with the same regular/noncollinear-critical/collinear-critical stratification.

`DensityUniqueness` proves that, for a unit source with `A > 0`, agreement with the full triple or any marked pair is equivalent to equality with the source rank-one projection. The unknown matrix is an arbitrary complex positive-semidefinite trace-one matrix. The proof does not assume that it has real entries or rank one. After support is restricted to the source line, Hermitian symmetry and trace one determine the matrix.

`DensityFaces` proves that each marked pair's 18 coordinate expectations gives the same set of compatible complex density matrices as the full 27. This holds for **every unit source**, including both critical strata. These are literal finite-observation equivalences, not only equivalences of predicates quantifying over all directions.

### Tangent metric and multiplication Gram

`MetricWitness` connects the actual tangent Fréchet derivative at a unit source to the witness quadratic form: its explicit squared coordinate Euclidean norm is twice the witness evaluation. This is proved for the full triple and all three pairs. The theorem uses `sqTriple` and `sqPair`; it does not identify those forms with the default nested-product norm on the ambient Lean types.

`MultiplicationGram` defines the actual Cayley–Dickson product and proves the action of its explicit left-multiplication matrix. Its Gram identity is proved without a normalization assumption. On unit sources, the Gram matrix determines the oriented bivector through the displayed algebraic `P7`/`P14` inversion and also recovers the marked axis.

Writing `N_s = L_sᵀ L_s`, `b_s = 2 u_s ∧ v_s`, and `z_s = -2 u_s × v_s`, the checked unit-source distance identity is

$$
\|N_s-N_t\|_{HS}^2 = 4\bigl(\lVert b_s-b_t\rVert^2 + \lVert z_s-z_t\rVert^2\bigr),
$$

where the bivector squared norm is one half of the squared Hilbert–Schmidt norm of its skew matrix. The algebraic inversion does not establish a general representation-theoretic or orthogonality theorem for the decomposition. Sharp Gram-noise constants remain separate obligations.

### Spectral statements and their domain

`MatrixSpectra` gives general critical matrix entries and full characteristic determinants on the aligned slice `A = 0`, `z = k e₃`, including `k = 0`. The block decomposition uses explicit coordinate permutations. `CriticalGap` proves least-positive-characteristic-root statements for the actual witnesses on that slice, including the endpoint gaps 1 and 3.

`TripleNormalForm` proves the full characteristic determinant of `W₃/3` for the normalized source `(a + b e₁, c e₂)`. These are full 16-dimensional determinants, with polynomial factor multiplicities. No theorem here reduces every source or every critical orientation to these special families. A general bridge from characteristic factor multiplicity to Mathlib eigenspace dimension is also separate from these statements.

## Current integration status and geometric boundary

The 51 audit sources cover 2,454 distinct selections across the 453-module project. The complete workflow remains the integration gate for each published commit.

The density-face geometric obligation is now completed. The new proofs construct actual supported density matrices, identify their affine hull, and transfer its dimension through an injective real-linear compression/expansion map. The final dimensions **0, 35, 48** and exposed-face predicates are established for the literal finite measurement sets. [The former plan](docs/DENSITY_FACE_PLAN.md) points to the implemented construction.

The individual fiber topology obligation is also completed. Standard coordinate and subspace topologies lead to actual sphere homeomorphisms; their compatibility with negation gives actual quotient homeomorphisms. The critical source locus has a separate `S¹³` homeomorphism. These results concern the fibers and source locus, while the global topology of the observation image remains on the list below.

## Reproducible verification procedure

The tracked `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` identify the compiler and dependency revisions. With Elan available, run:

```sh
elan toolchain install "$(cat lean-toolchain)"
lake update
git diff --exit-code -- lake-manifest.json
lake exe cache get
bash scripts/verify.sh
```

The verification script performs these gates:

1. Record the compiler version, source commit, working-tree status, Mathlib revision, and SHA-256 hashes of the Lean sources, audit sources, dependency files, and verification scripts.
2. Run the independent exact-integer multiplication check described below.
3. Build the project modules sequentially in dependency order, then run a mandatory default-target build of the complete root library. Every command must succeed; the log pipelines preserve failure exit codes.
4. Reject `sorryAx` and admitted-proof warnings in the build log.
5. Run `CoreAudit.lean` and every `Audit*.lean`. For each log, `scripts/check_axioms.py --source` requires exactly the declaration names and repetition counts requested by that audit source. Empty, incomplete, extra, or unexpected-axiom audit results fail the check.
6. Require every audited axiom dependency to be one of `propext`, `Classical.choice`, or `Quot.sound`.
7. Check all 30 Chapter 20 audits for exhaustive coverage of the 2,121 public declarations in 415 modules, including the complex structure, window and slice frame interfaces, with no admission or additional-axiom commands.
8. Recheck the source hashes so concurrent source changes invalidate the run.

CI uses this same script with a 180-minute job allowance for the initial full build. It checks that dependency updating leaves the tracked manifest unchanged, and caches only the project build directory `.lake/build` under keys containing the toolchain, manifest, and commit. A cache restore does not skip normal Lake rebuilding or any audit. Diagnostics are uploaded on success or failure. Newer runs on the same ref cancel obsolete in-progress runs.

Relevant outputs include `build.log`, the individual `Audit*.lean.log` and `CoreAudit.lean.log` files, `source-commit.log`, `source-status.log`, `source-hashes.log`, `toolchain.log`, `mathlib-revision.log`, and `independent-gram.log`. A working-tree status showing source changes must be considered alongside the commit ID; the commit ID alone then does not identify the entire checked source snapshot.

The separate `lean-smoke.yml` workflow compiles a generic Mathlib example. It is a toolchain diagnostic, not evidence for the repository's mathematical declarations.

## Independent integer multiplication check

`scripts/check_multiplication_gram.py` reconstructs Cayley–Dickson multiplication recursively with integer arithmetic. It does not import the Lean cross-product table or use the proposed closed associator formula. Instead, it reads the explicit `leftMul` table from the current Lean source, restricts its entry parser to integer constants, coordinate fields, and unary minus, and compares that table with the recursive algebra.

It checks **4,096** individual left-action entries on basis pairs. It then checks **34,816** Gram entries, using the 136 vectors `eₐ + eᵦ` with `a ≤ b` and an independently computed octonionic associator. The source hash is printed with the result. These are exact comparisons, not floating-point sampling.

This check is included as an additional CI gate. It does not supply a Lean proof term, check axiom dependencies, or verify every theorem about the Gram inverse and its norm. Its successful output is preserved in [independent-gram.txt](verification/2026-12-04/independent-gram.txt). The separate 18-declaration Lean audit of `MultiplicationGram` also passed; the integer check is additional evidence rather than a replacement for that audit.

## Remaining manuscript obligations

The following manuscript work remains after the checks recorded above:

- General orientation reduction for the critical and regular spectral problems; the general marked-pair spectral formula and the sharp fixed-`A` bounds. Existing scalar polynomial certificates do not establish the missing link to every full witness matrix.
- The remaining sharp finite-distance and distance-to-fiber estimates and verification-protocol statements beyond the bounds explicitly audited.
- The critical image and normalized-zero-divisor assertions beyond the proved critical source locus; global observation-image quotient topology, homogeneous-space and quadric constructions, and cohomology. Individual sphere and projective fiber identifications are now implemented.
- The vector bundles, connections, characteristic classes, Chern numbers, triviality and nonextension results, and related K-theoretic statements.
- Sharp multiplication-Gram perturbation constants, the refined qutrit quotient, its fibers and metric identity, and the positivity versus complete positivity analysis.
- The global homotopy decomposition of Section 10, the exact suspension and attaching-class result of Section 13, and the Kahler rigidity result of Section 15.
- The 25 remaining results in the version 4.15 [Chapter 20 map](docs/CHAPTER20_FORMALIZATION.md). These include the sharp Fourier tests for 20.1, the Brody mean-dimension formula in 20.22, optimization arguments, and compact-source dependencies on Chapter 19.
- The remaining preparation, no-go, and many-body claims of the manuscript.

These limitations do not remove the verified derivative, rank, support, or aligned spectral results listed above. They identify separate statements for which no completed Lean formalization is claimed here.
