# Verification ledger

## Evidence for the 4 December baseline

**193 distinct selected declarations have passed Lean compilation and axiom audits: 117 in pinned historical CI jobs and 76 in six local module audits.** The [evidence manifest](verification/2026-12-04/manifest.json) identifies the checked source snapshot, compiler and Mathlib revisions, selected declarations, log hashes, and compiled-module hashes. The baseline audit sources name **193 distinct declarations**, represented by **246 printed records across 17 audit files**. The 53 records in `Audit.lean` duplicate declarations in the specialized audits.

The source-coverage count is not a count of manuscript theorems or a percentage of the manuscript formalized. The archived package records the checks run on that snapshot. Successful selected audits establish the declarations they print, including their transitive axiom dependencies; they do not establish every manuscript claim.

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

This comparison establishes source continuity for the historical 117-declaration evidence. It does not rerun Lean or independently re-audit the historical outputs. The historical and local selected sets are disjoint, and their union is exactly the current 193-declaration audit coverage.

## Interpretation of the spectral result

The successful spectral job finished its audit on **4 December 2026 at 04:05:01 UTC**. It built `MatrixSpectra` in about 21 minutes, `CriticalGap` in about five seconds, and `TripleNormalForm` in about 24 minutes. The long build was caused by the explicit matrix proofs; it was not a remaining failure of the determinant-rescaling argument.

The overall run also contained failing jobs for other modules. Its overall failure does not invalidate this successful spectral job, and this successful job does not establish that the overall project passed. The spectral source files and their dependencies were unchanged between this evidence commit and `4057725afc1857f45037ac446f94cfe5e383b6c3`.

## What the verified statements establish

### Algebra, image, and fibers

The checked core contains the explicit seven-dimensional cross-product identities, the Hopf norm identity, the order-three source rotation, and equivalence of each marked pair with the full triple. The real source fibers are classified algebraically in the regular and critical strata. `ImageEquations` proves both necessity and sufficiency of its image conditions, including constructive lifts.

`FiberPlanes` identifies critical fibers with the **entire normalized unit spheres** of explicit linear subspaces of real dimension six or seven. This is stronger than a tangent-space dimension computation. It is not yet a formal construction of the corresponding sphere homeomorphisms or projective quotient topology.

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

## Integration status and geometric boundary of the baseline

The 4 December snapshot included 26 source modules and 17 audit files. Its archived local and historical evidence covers every declaration selected by those audits. The full workflow builds the library and audits every declaration selected at the revision it checks.

No affine dimension theorem or separately packaged convex-face predicate for the density solution sets is asserted. The complex kernel dimensions **1, 6, 7** are checked, and all pair/triple finite-data solution sets are now proved equal. The manuscript's affine dimensions **0, 35, 48** still require further formal work. The proposed next steps are documented as an unverified plan in [docs/DENSITY_FACE_PLAN.md](docs/DENSITY_FACE_PLAN.md).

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
7. Recheck the source hashes so concurrent source changes invalidate the run.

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
- Affine geometry and dimensions of the full density faces, including the 0, 35, 48 dimension statements. Finite-data solution-set equality, support, and kernel dimension statements do not complete this formalization.
- Formal sphere and projective fiber identifications, global quotient topology, and the associated homogeneous-space, quadric, and cohomology constructions.
- The vector bundles, connections, characteristic classes, Chern numbers, triviality and nonextension results, and related K-theoretic statements.
- Sharp multiplication-Gram perturbation constants, the refined qutrit quotient, its fibers and metric identity, and the positivity versus complete positivity analysis.
- The remaining preparation, no-go, and many-body claims of the manuscript.

These limitations do not remove the verified derivative, rank, support, or aligned spectral results listed above. They identify separate statements for which no completed Lean formalization is claimed here.

## Manuscript v4.2 additions

| Source | Checked statement | Connection to the manuscript |
|---|---|---|
| `BrodyTrace`, `BrodyFourier`, `BrodyProjector` | Fourier inversion for a continuous integrable planar kernel with a nonnegative integrable Fourier density, positivity of an integrated cosine mode, the trace lower bound and the rank-one overlap formula. | These give the reverse integral inequality in the proof of Theorem 20.5 on a compact measured window. Scaling can be incorporated in the window's coordinate map. |
| `BrodyWindow` | On a bounded measurable planar window, a test that is nonpositive outside a ball and overlap bounded locally by the normalized Gaussian plus an error give an upper bound on the double integral. | This proves the integral comparison in the forward inequality in Theorem 20.5. The estimate on the overlap of the holomorphic lifts is a hypothesis. |
| `HexagonalModes` | The six shortest vectors of the triangular quadratic form, the gap to the next shell, a uniform estimate for polynomially weighted Gaussian tails, and the minimum of the first-shell trigonometric polynomial for each parity. | The peak coefficients in Proposition 20.7 follow from the stated uniform first-shell approximation. The construction of the associated holomorphic theta map and the derivation of its energy expansion remain open here. |
| `BrodyBounds` | A bound on the peak of a periodic candidate yields a bound on the deficit, which combines with the Fourier estimate to give the exponential rate. The sharper two-sided estimates imply the polynomial exponent and logarithmic remainder. | The sequence `D` and exponent `B` are parameters. Applying the results to the geometric deficit $1-\rho_{1,d}$ and specializing $B=\pi/\sqrt{3}$ in Theorems 20.1 and 20.17 requires the geometric estimates and the sharp planar Fourier certificate. The local holomorphic estimates, thin-annulus argument and full asymptotics for Brody energy density remain open here. |
| `CriticalDistinguishability` | At each noncollinear critical unit source, two distinct positive trace-one states of ranks 1 and 6 reproduce all 27 coordinates. A projective measurement gives probabilities 1 and 1/6 on these states. | The six-dimensional witness kernel and the coordinate observables are those of the existing project. The theorem constructs a rank-one state and a uniform mixture in that kernel. A second result instantiates the source with $u=3e_1/5$ and $v=4e_2/5$. |

To build and audit these additions after fetching the pinned Mathlib cache:

```sh
lake build SedenionicHopf.BrodyBounds SedenionicHopf.BrodyProjector SedenionicHopf.BrodyWindow
lake build SedenionicHopf.HexagonalModes SedenionicHopf.CriticalDistinguishability
lake env lean AuditBrody.lean > AuditBrody.lean.log
python3 scripts/check_axioms.py --source AuditBrody.lean AuditBrody.lean.log
lake env lean AuditCriticalDistinguishability.lean > AuditCriticalDistinguishability.lean.log
python3 scripts/check_axioms.py --source AuditCriticalDistinguishability.lean AuditCriticalDistinguishability.lean.log
```
