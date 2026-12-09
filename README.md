# Sedenionic Hopf Geometry — Lean 4 formalization

[![Lean 4 verification](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml)

This repository formalizes selected results from *Sedenionic Hopf Geometry*, using explicit real coordinates, actual Mathlib matrices, and Lean proofs. The original algebraic baseline follows version 1.8. The extensions for **version 4.13** cover Theorem 3.1, the critical-source-locus assertion of Corollary 3.2, Theorem 6.2, and the compatible-state part of Corollary 6.3. A further extension proves concrete analytical foundations of **Chapter 20**, including its elementary admissible Schwartz test and the finite-radius Fourier integral comparison. The full 43 numbered results of Chapter 20 remain open. The toolchain is **Lean 4.19.0**, with Mathlib and its dependencies locked by `lake-manifest.json`.

**Current recorded evidence covers 549 distinct selected declarations: 333 in the successful complete fiber-topology CI run, plus 216 public definitions, instances, and theorems in the locally compiled and exhaustively axiom-audited Chapter 20 extension.** The [complete parent run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48384717949) passed at commit `4f1bfce9ca6ace2b8e0744def1ef02744d9e53d2` on 9 December 2026; its full log was inspected. All 59 parent module and audit sources are unchanged. Exact source hashes, build/audit logs, and the unchanged-parent receipt are in the [Chapter 20 evidence package](verification/2026-12-09-chapter20/manifest.json). The earlier [fiber-topology](verification/2026-12-09-fiber-topology/manifest.json) and [density-face](verification/2026-12-09/manifest.json) evidence is retained. Full integration for each published commit is tracked by [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml). [VERIFICATION.md](VERIFICATION.md) records the exact mathematical scope and remaining manuscript obligations.

## Verified scope

The source coordinates are `(a, b, u₁, …, u₇, v₁, …, v₇)`, where `u, v ∈ ℝ⁷`. The three marked blocks each have nine real observation coordinates. Their matrices are constructed explicitly; the required algebraic identities are proved from those constructions.

| Area | Verified result and its scope |
|---|---|
| Algebra and fibers | Seven-dimensional cross-product identities; the Hopf norm identity; the order-three source rotation; equivalence of each of the three marked pairs with the full triple; regular fibers up to sign; explicit critical fiber descriptions. |
| Image equations | Necessary and sufficient conditions for the observation image, with explicit lifts in the regular and critical cases. |
| Fiber topology and projective quotients | The actual real fibers, with their inherited topology, are homeomorphic to `S⁰`, `S⁵`, and `S⁶`. Their antipodal quotients are respectively a point, `ℝP⁵`, and `ℝP⁶`, using the standard quotient topology. The rank-loss locus is exactly `A = 0` and is homeomorphic to `S¹³`. |
| Derivatives and ranks | The coordinate first variation is the actual Fréchet derivative. Its restriction to the kernel of the source norm derivative has rank 15, 10, or 9 on the regular, noncollinear critical, or collinear critical stratum, respectively. All three marked pairs have the same rank as the triple. |
| Stability | Global square-root Hölder completion bounds for all three pairs; optimality against every exponent greater than 1/2; local sharpness at the collinear pole for the first pair; exact scalar closing-gap limits. |
| Witness matrices | Explicit Clifford matrices, the marked involutions, positive-semidefinite complex witnesses, and exact quadratic secant identities. |
| Real and complex witness kernels | The real kernel unit spheres equal the fibers; every pair kernel equals the triple kernel; the complex kernel dimensions are 1, 6, 7. |
| Complex density support and finite data | At a unit source and for arbitrary positive-semidefinite complex matrices of trace one, matching the nine coordinates per selected block is equivalent to support in the selected witness kernel. Each marked pair's 18 observations gives the same solution set as the full 27, including critical sources. |
| Regular density uniqueness | For a unit source with `A > 0`, the triple or any marked pair uniquely determines the source projection among all complex density matrices. No reality or purity assumption is imposed on the unknown state. |
| Density-face geometry and dimensions | The literal compatible complex density set is a nonempty exposed convex face. Its real affine dimension is 0, 35, or 48 in the three source strata. Any two distinct marked blocks define the same face and dimension. A separate theorem identifies the real-coordinate predicate with the paper's full complex trace equations. |
| Tangent metric | At a unit source, the squared coordinate Euclidean norm of the actual tangent derivative is twice the witness quadratic form, for the triple and all three pairs. |
| Multiplication Gram reconstruction | The actual Cayley–Dickson left-multiplication Gram determines the oriented bivector and marked axis, with an exact Hilbert–Schmidt distance identity on unit sources. |
| Characteristic determinants | Full 16-dimensional factorizations on the aligned critical slice and the canonical triple source family. The aligned critical slice also has verified least-positive-characteristic-root statements, including the collinear endpoint. General orientation reduction remains outstanding. |
| Chapter 20 analytical foundations | Infinite rank of the exponential kernel on any complex Euclidean ball; actual Fourier positivity and matrix-integral comparison; normalized homogeneous projectors; explicit first-moment boundary error; uniform averaging over all centers; and a complete elementary Gaussian Schwartz certificate. The finite-radius obstruction states its Gaussian-overlap hypothesis explicitly. |

The rank strata above use `A = a² + b²`: the regular case has `A > 0`; the two critical cases have `A = 0`, distinguished by whether `u × v` is nonzero. Fiber and tangent-rank statements carry the normalization hypotheses stated in their Lean declarations.

### Spectral results: precise restrictions

On the critical slice `A = 0`, `z = k e₃`, with `k² + d² + ξ² = 1`, put `r² = d² + ξ²` and `0 ≤ r ≤ 1`. For `H₂ = (K₀ + K₁)/2` and `H₃ = (K₀ + K₁ + K₂)/3`, the proved determinants are

$$
\det(xI-H_2)=(x^2-1)^6\left(x^4-\frac{3r^2+2}{4}x^2+\frac{(3r^2-1)^2}{16}\right),
$$

$$
\det(xI-H_3)=(x^2-1)^6x^2(x^2-r^2).
$$

For `r < 1`, the least positive characteristic roots of the actual witnesses `W₂` and `W₃` are `2 − (3r + √(4 − 3r²))/2` and `3(1 − r)`. At the collinear endpoint `k = 0`, their least positive roots are **1** and **3**. The closing root has joined the kernel there; its one-sided limit is distinct from the positive endpoint gap.

`TripleNormalForm` proves the complete characteristic determinant of `W₃/3` for the unit source `(a + b e₁, c e₂)`, including degenerate parameter values. The passage from every source to this canonical family, or from every critical axis to `e₃`, has not been formalized. Polynomial factor multiplicities are retained, but a general identification with Mathlib eigenspace dimensions is a separate obligation.

## Chapter 20: concrete analytical foundations

Fourteen new modules prove the kernel, Fourier, projector, ball-geometry and
averaging arguments used in Chapter 20. The main assembled result is
`LocalFourierObstruction.quantitative_fourier_obstruction`. For
`m = Module.finrank ℝ V`, it proves

$$
\frac{R^m}{d}\left(\widehat a(0)-\frac{mR}{T}M_1(a)\right)
\le a(0)\left(1+\varepsilon\,|B_R|\right),
\qquad M_1(a)=\int_V\|v\|\,|a(v)|\,dv.
$$

Here `V` is the actual finite-dimensional Euclidean space, `d > 0`,
`R,T > 0`, and `ε ≥ 0`. The test `a` is a real-valued Schwartz function
with a nonnegative literal Fourier transform and `a(x) ≤ 0` for `‖x‖ ≥ 1`.
The coordinate field `G : V → Fin d → ℂ` is measurable and nonzero almost
everywhere on `B_T`. Its normalized projector is explicitly
`G G* / sum |Gᵢ|²`. The remaining geometric hypothesis is

$$
\operatorname{Tr}(P(x)P(y))
\le e^{-\pi\|x-y\|^2}+\varepsilon
\quad\text{for }\|x-y\|\le R.
$$

The integral comparison is derived from Fourier inversion and Fubini,
the scalar/traceless decomposition `P = I/d + (P-I/d)`, a genuine
change-of-variables identity for the overlap of two balls, and an explicit
bound for the relative lost volume. The code proves the required
integrability statements and cancels the positive volume of the actual
ball. The error is confined to the interaction ball of radius `R`.

`GaussianFourierCertificate.exists_elementary_certificate` constructs

$$
a_n(x)=(1-\|x\|^2)e^{-(n+1)\|x\|^2}
$$

as an actual `SchwartzMap` in real dimension `2*n`. All derivatives and
decay bounds are proved, as are its radiality, spatial sign, literal
Fourier formula, and strict Fourier positivity at zero. Its exact exponent
is `B = (n+1)^(1+1/n)/2`; the specializations give `B = 2` for `n = 1`
and `2*B = 6^(6/5)` for `n = 5`. This completes the unnumbered elementary
test calculation after Theorem 20.5, without importing an external sharp
packing certificate.

`BallAverages.uniform_energy_upper_bound` separately proves that a fixed
local mean-deficit bound implies an eventual bound on energy averages,
uniformly over **all** centers of the growing balls. `ExponentialKernel`
proves that the polarized flat kernel has no finite coordinate
representation on any positive-radius complex Euclidean ball.

These results do not yet prove the projective capacity bound in 20.5.
The holomorphic gauge and polarization arguments in 20.3--20.4, their
uniform quantitative estimates, and the final capacity construction
remain to be formalized. The theta constructions, advanced moment
bounds, and compact-source dependencies from Chapter 19 are also separate.
The [complete 43-result scope and dependency map](docs/CHAPTER20_FORMALIZATION.md)
states these boundaries for every numbered result.

The two Chapter 20 audit files select every public non-abbreviation
declaration exactly once: **163** in `AuditChapter20Fourier.lean` and **53**
in `AuditChapter20Integral.lean`. The new
`scripts/check_chapter20_coverage.py` enforces this 216-declaration coverage
and rejects admission or additional-axiom commands in these modules.
Both audits passed, allowing only `propext`, `Classical.choice`, and
`Quot.sound`; the combined new-target build also passed.

## Fiber topology extension for v4.13

`SubspaceSphere`, `AntipodalQuotient`, `FiberTopology`, `FiberObservation`, `FiberProjective`, and `CriticalLocus` construct the sphere and projective homeomorphisms of Theorem 3.1. The three final classification statements combine these homeomorphisms with the ranks **15, 10, 9** of the actual tangent Frechet derivative. Their hypotheses use the manuscript's axis `z`, with a proved bridge to `u × v`.

The source and its fibers retain their standard coordinate and subspace topologies. An explicit continuous linear coordinate equivalence proves that its Euclidean squared norm is `sourceSq`; the proof accounts for the different default norm on nested products. Orthonormal coordinates identify the witness-kernel unit spheres with `S⁰`, `S⁵`, and `S⁶`. The homeomorphisms preserve negation and descend through the actual antipodal quotient topology. The regular quotient has an explicit homeomorphism to `PUnit`.

The critical-locus module proves `rankF s < 15 ↔ A s = 0` for unit sources and constructs a homeomorphism from the actual rank-loss locus to `S¹³`. This is the first assertion of Corollary 3.2. The corollary's critical-image and zero-divisor assertions remain separate obligations.

All **79 public definitions, instances, and theorems** in these six modules are covered exactly once by `AuditFiberGeometry.lean` (56) and `AuditFiberClassification.lean` (23). Both audits passed, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Type abbreviations contain no separate proof. The audits include the constructed homeomorphisms, quotient relation, and named instances as well as the theorems. See the [formalization map and proof explanation](docs/FIBER_TOPOLOGY_FORMALIZATION.md).

## Density-face extension for v4.13

The new modules `DensityGeometry`, `KernelEmbedding`, `DensityCompression`, `SupportedDensity`, `DensityExposed`, and `DensityFaceDimensions` prove the geometry of the actual positive-semidefinite trace-one solution set in `Matrix (Fin 16) (Fin 16) ℂ`.

The dimension is `Module.finrank ℝ (affineSpan ℝ (compatibleStates s)).direction`. It is proved to equal the square of the complex witness-kernel dimension minus one. The proof constructs orthonormal coordinates on the support, proves the compression/expansion inverse identities, and computes the affine hull of the positive density set using two normalized Gram matrices. It also proves `IsExposed`, `Convex`, `IsExtreme`, regular singleton uniqueness, and the result for any distinct labels `i j : Fin 3`.

All **61 public theorems** in these six modules are covered exactly once by `AuditDensityGeometry.lean` (34) and `AuditDensityDimensions.lean` (27). Both audits passed, allowing only `propext`, `Classical.choice`, and `Quot.sound`. No admitted proof or additional axiom is used. See the [formalization map and proof explanation](docs/DENSITY_FACE_FORMALIZATION.md).

## Earlier local checks, 4 December 2026

All six module builds and their exact-coverage axiom audits passed with Lean 4.19.0 and the pinned Mathlib revision. The audit logs permit only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Selected audit declarations | Locally checked scope |
|---|---:|---|
| `WitnessKernels` | 23 | Real kernel unit spheres equal the fibers; all three real and complex pair kernels equal the triple kernel; complex kernel dimensions 1, 6, 7. |
| `FiniteMeasurements` | 7 | Nine coordinate observables per selected block are equivalent to all real directions; finite-data support characterization; actual Clifford projector compression. |
| `MetricWitness` | 9 | Exact metric–witness identity at a unit source for the actual tangent Fréchet derivative of the triple and all three pairs, using the explicit coordinate Euclidean quadratic form. |
| `MultiplicationGram` | 18 | Actual Cayley–Dickson left multiplication, complete Gram identity, associator inversion, oriented bivector and axis recovery, and exact Hilbert–Schmidt secant identity. |
| `DensityUniqueness` | 15 | Source density and support; uniqueness among all complex positive-semidefinite trace-one matrices for regular triple data and for each marked pair. |
| `DensityFaces` | 4 | Each pair's 18 coordinate expectations defines the same complex density-matrix solution set as the full 27, for every unit source, including both critical strata. |
| **Local total** | **76** | **117 historical + 76 local = 193 distinct selected declarations.** |

The baseline audit sources name 193 distinct declarations, represented by 246 printed records across 17 audit files; the 53 records of `Audit.lean` duplicate specialized audits. The density-face extension added 61 distinct declarations in two audit files, reaching 254 declarations and 307 printed records. The fiber-topology extension added another 79 declarations in two audits, reaching 333 declarations and 386 printed records. The Chapter 20 foundation extension adds 216 public declarations in two audits, bringing the current selection to **549 distinct declarations and 602 printed records across 23 files**, with **52 source modules**. These counts describe formal declarations, not the number or percentage of manuscript theorems.

The earlier `DensityFaces` module establishes equality of the finite-data solution sets. The new `DensityExposed` and `DensityFaceDimensions` modules complete the separate geometric face predicates and the affine dimensions **0, 35, 48**.

## Reproduce the verification

From a checkout with Elan installed and available on `PATH`, run:

```sh
elan toolchain install "$(cat lean-toolchain)"
lake update
git diff --exit-code -- lake-manifest.json
lake exe cache get
bash scripts/verify.sh
```

`scripts/verify.sh` records the toolchain, source commit, working-tree status, Mathlib revision, and source hashes. It runs the independent integer check, builds the project modules sequentially in dependency order, and then performs a mandatory complete root-library build. Sequential staging avoids competing memory-heavy Mathlib imports. The script rejects admitted-proof warnings, runs `CoreAudit.lean` and every `Audit*.lean`, and requires each audit log to contain exactly the declarations named by its source file. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. It also checks exhaustive public-declaration coverage of the Chapter 20 extension. Finally it checks that the hashed sources have not changed during verification.

The GitHub Actions workflow runs the same script with a three-hour allowance for the full initial build. It checks the dependency manifest, restores a project build cache keyed by the toolchain, manifest, and commit, and still runs normal Lake rebuilding and every audit after a cache restore. Available logs are uploaded even when verification fails. The separate compiler smoke test checks the toolchain installation; its success does not certify a manuscript result.

### Independent exact multiplication check

```sh
python3 scripts/check_multiplication_gram.py
```

This script reconstructs Cayley–Dickson multiplication recursively, without using the seven-dimensional cross-product table or the proposed associator matrix formula. It parses the actual `leftMul` coefficient table from the Lean source and performs:

- **4,096** exact integer comparisons for left multiplication on basis pairs.
- **34,816** exact integer Gram-entry comparisons at the 136 vectors `eₐ + eᵦ`, with `a ≤ b`.

The output includes the checked source's SHA-256 hash. These checks are independent algebraic evidence for the coefficient table and Gram construction; they do not replace Lean compilation or the axiom audit, and do not certify all the reconstruction and distance theorems in `MultiplicationGram`.

## Evidence and remaining work

The historically CI-verified 117-declaration set consists of the [76-declaration baseline](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47241685223), the [16-declaration analytic audit](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/job/144788058868), the [12-declaration complex-support audit](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47261648433/job/144802279034), and the [13-declaration spectral audit](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47257399941/job/144788058680). These are successful individual jobs at their pinned commits; an overall run can have failed in another module. The additional six local audits passed for 76 further distinct declarations, bringing the selected verified total to 193. Complete local build and audit logs, source hashes, and the historical-source comparison are preserved in [verification/2026-12-04](verification/2026-12-04/).

The complete 193-declaration baseline was subsequently verified together in [run 47273385077](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47273385077), including the complete root-library build, all 17 audits, and all 50 source-hash checks. The new 61-declaration extension and the unchanged-baseline comparison are recorded in [verification/2026-12-09](verification/2026-12-09/).

Further manuscript obligations include the general orientation and spectral reductions, remaining sharp finite-distance and fixed-`A` spectral bounds, global observation-image quotient topology, bundle and Chern-class constructions, sharp Gram-noise constants, and the qutrit quotient and related preparation claims. The full numbered results of Chapter 20 remain separate from the analytical foundations proved here. In particular this extension does not formalize Theorems 10.1, 13.4, or 15.1 of v4.13. See the [detailed ledger](VERIFICATION.md) for the distinction between these obligations and established results. Historical revision notes in `README_R2.md` are not the current verification ledger.
