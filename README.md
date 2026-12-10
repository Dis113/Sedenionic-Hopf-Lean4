# Sedenionic Hopf Geometry — Lean 4 formalization

[![Lean 4 verification](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml)

This repository formalizes selected results from *Sedenionic Hopf Geometry*, using explicit real coordinates, actual Mathlib matrices, and Lean proofs. The original algebraic baseline follows version 1.8. The extensions for **version 4.13** cover Theorem 3.1, the critical-source-locus assertion of Corollary 3.2, Theorem 6.2, and the compatible-state part of Corollary 6.3. The **Chapter 20** formalization includes its elementary admissible Schwartz test, the finite-radius Fourier integral comparison, and the complete Gaussian correlation **Lemma 20.9** for the actual Bargmann integral. The latest continuation proves the **exact-flat Fubini--Study obstruction for actual projective maps**, expressed through local holomorphic lifts, together with a constructive harmonic gauge, holomorphic polarization, and quantitative radial-gauge and central Cauchy-projection estimates. **The full quantitative Lemma 20.3 and the other 41 numbered results besides 20.9 remain open.** The toolchain is **Lean 4.19.0**, with Mathlib and its dependencies locked by `lake-manifest.json`.

**Current recorded evidence covers 846 distinct selected declarations: 709 in the successful complete Gaussian-correlation CI run, plus 137 exhaustively audited declarations in the holomorphic-gauge continuation.** The [complete parent run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431452845) passed at commit `cf8b418a33bb48fdf7fff40fd4f405ffa0505933`; its full log was inspected, as was the successful [PR integration run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431464842). All 89 parent module and audit sources are unchanged. Exact source hashes, build/audit logs and the parent-CI receipt are in the [holomorphic-gauge evidence package](verification/2026-12-10-holomorphic-gauge/manifest.json). The earlier [Gaussian-correlation](verification/2026-12-10-gaussian-correlation/manifest.json), [Chapter 20 foundation](verification/2026-12-09-chapter20/manifest.json), [fiber-topology](verification/2026-12-09-fiber-topology/manifest.json), and [density-face](verification/2026-12-09/manifest.json) evidence is retained. The complete repository selection is **78 modules, 25 audits and 899 printed records**. Full integration for each published commit is tracked by [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml); [VERIFICATION.md](VERIFICATION.md) distinguishes local verification from that commit-specific gate.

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
| Chapter 20, Lemma 20.9 | Both exact Gaussian correlation identities for the actual compactly supported Bargmann integral; actual spectral square integrability; the sharp total integral bound; and a quantitative, dimension-independent-in-the-target version of the contextual window bound. |
| Chapter 20, exact-flat obstruction | No holomorphic map from a positive-radius ball in positive complex dimension to a finite-dimensional projective space has the Euclidean flat Fubini--Study metric throughout the ball. Holomorphicity and the metric are defined by actual local lifts, proved equivalent to normalized affine-chart lifts, and the metric is proved independent of the representative. |
| Chapter 20, constructive gauge and Cauchy estimates | An actual harmonic conjugate and Gaussian norm normalization; polarization derived from the diagonal norm identity; a radial gauge with error at most `epsilon * norm(z)` from an explicit derivative defect; and the central Cauchy-projection error at most `2 * R * epsilon` from an actual bound on `barDerivative f`. |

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

## Chapter 20: exact-flat projective obstruction and holomorphic gauge

`Chapter20HolomorphicGauge.no_flat_projective_map_on_ball` proves the
qualitative exact-flat obstruction for every `n >= 1`, finite target
dimension `d`, and radius `R > 0`. Its target is the actual Mathlib type
`Projectivization ℂ (EuclideanSpace ℂ (Fin d))`. The input is a map on the
source space with local nonzero holomorphic representatives near every
point of the ball. The conclusion excludes an everywhere Euclidean flat
Fubini--Study metric on that ball.

The local model is explicit: `ProjectiveHolomorphic.HasHolomorphicLiftAt`
is proved equivalent to a representative normalized by a fixed complex
linear functional `L(F) = 1`. The metric is constructed from the actual
complex derivative, and two local representatives of the same projective
map are proved to give the same metric. No global lift on the original
ball is assumed. The proof chooses a local lift near the origin, shrinks
to a smaller ball, and uses this independence to transfer flatness.

For a nonzero holomorphic vector-valued function on a disk, the code
derives the actual real Laplacian formula

$$
\Delta\log\|F\|^2
=4\frac{\|F'\|^2\|F\|^2-|\langle F,F'\rangle|^2}{\|F\|^4}.
$$

Thus the metric density is `laplacian (potential F) / (4*pi)`.
If this density were identically one, then
`v(z) = log(norm(F(z))^2) - pi*norm(z)^2` would be harmonic.
`ComplexHarmonic` constructs its holomorphic potential by the literal
radial integral of its Wirtinger derivative and proves
`v(z) = v(0) + 2*re(H(z))`. The nonzero scalar gauge

$$
G(z)=e^{-v(0)/2-H(z)}F(z)
$$

is holomorphic, represents the same projective point, and satisfies
`norm(G(z))^2 = exp(pi*norm(z)^2)`.
`HolomorphicPolarization` then derives

$$
\sum_j G_j(z)\overline{G_j(w)}=e^{\pi z\overline w}
$$

on a smaller disk from that diagonal identity and holomorphicity.
The previously proved infinite-rank theorem for the exponential kernel
gives the contradiction. Restriction to an actual unit coordinate line
extends the obstruction to every positive source dimension. Neither the
Gaussian normalization nor the off-diagonal kernel identity is an input
assumption of the final obstruction theorem.

Two quantitative components are also completed. For an actual
holomorphic covector field `g`, `ControlledHolomorphicGauge` constructs
the radial gauge from the derivative defect

$$
|D_{\mathbb R}v(x)[w]-2\Re(g(x)[w])|\le\varepsilon\|w\|
$$

and proves
`abs(log(norm(G(z))^2) - pi*norm(z)^2) <= epsilon*norm(z)`.
`CauchyProjection` constructs the literal circle-integral projection
`P_R`, proves its holomorphicity and norm estimates, and proves that it
reproduces holomorphic functions. `CauchyProjectionError` derives

$$
\|P_Rf(0)-f(0)\|\le2R\varepsilon
$$

for an actual `C^1` function near the closed disk with
`norm(barDerivative f) <= epsilon`. The proof uses Green's formula on
an annulus and the limit of the small-circle mean. This error theorem
is at the center of the fixed projection circle.

All **137 public declarations in 13 modules** are selected exactly once
by `AuditChapter20Holomorphic.lean`. Their combined import-closure build
and exhaustive axiom audit passed; only `propext`, `Classical.choice`,
and `Quot.sound` occur. The exact source snapshot and logs are in the
[evidence package](verification/2026-12-10-holomorphic-gauge/manifest.json).

**The quantitative Lemma 20.3 remains open.** Its uniform
mean-deficit-to-pointwise estimates, global holomorphic lift on the
required polydisk, the fixed-circle error bound throughout the inner
disk and its several-variable iteration, and construction of the
approximating holomorphic gradient from a small mixed Hessian are not
yet proved. The qualitative obstruction alone does not establish a
uniform capacity gap or the compactness and attainment needed for it.
The complete numbered-result count remains **1 of 43: Lemma 20.9**.

## Chapter 20: complete Gaussian correlation lemma 20.9

`Chapter20GaussianCorrelation.lemma_20_9` and its concrete complex-space
specialization `lemma_20_9_complex` prove the full correlation lemma for

$$
F(z)=\int_{B_T}e^{\pi\sum_jz_j\overline{w_j}}G(w)e^{-\pi\|w\|^2}\,dw.
$$

The input assumptions are coordinatewise integrability of `G` on the
actual ball, `T >= 0`, and `lambda > 0`. The theorem uses the existing
Euclidean norm, its natural Borel structure and Lebesgue measure. Define
`p(x) = exp(-pi*lambda*norm(x)^2) F(x)F(x)*`, `b = trace p`, and
`D(xi) = exp(pi*norm(xi)^2/(2*lambda))*fourier(b)(xi)`. For the literal
phase-weighted correlation `K` in the manuscript, the conclusions are

$$
\widehat K_h(\xi)
 =D(\xi)e^{-\pi\|\xi-\lambda Jh\|^2/(2\lambda)},
$$

$$
\int\operatorname{Tr}\bigl(p(x+h/2)p(x-h/2)\bigr)\,dx
 =\int |D(\xi)|^2e^{-\pi\lambda\|h+J\xi/\lambda\|^2}\,d\xi,
\qquad
\int|D|^2\le\lambda^n\left(\int b\right)^2.
$$

Here `Jz = i*z` and the real source dimension is `2*n`. Integrability of
`b` and `norm(D)^2` is a proved conclusion. No output Fourier identity,
contour shift or output-integrability condition is an assumption of the
final theorem. The second identity is also stated with the actual complex
`Matrix.trace`; its reality is proved from the constructed matrices.

For the contextual window, `window_deconvolved_norm_sq_integral_le`
assumes the actual input bound
`norm(G(w)) * exp(-pi*norm(w)^2/2) <= M` almost everywhere on the input
ball, using the **Euclidean target norm**, with `M >= 0`. For
`lambda = 1 + (S^2)^(-1)`, `S >= 1`, and `Vwindow = (S^2/2)^n`, it proves

$$
\int|D|^2\le128^n M^4 V_{\mathrm{window}}^2.
$$

The constant is uniform in the target dimension `d`, input radius `T`,
and window scale `S`. This gives an explicit version of the source's
`O(Vwindow^2)`. The preceding construction of a near-flat holomorphic
lift in 20.8, the estimate of `F-G`, and the linearization of `b` are
separate obligations; this lemma does not claim them.

The proof uses literal Gaussian integrals with independent real and
imaginary linear terms, absolute Gaussian majorants, Fourier/Fubini,
Parseval derived from integrable Fourier inversion, and the actual
outer-product Cauchy--Schwarz inequality. Thirteen new modules and all
**160 public declarations**, including the complex-structure interface,
passed their combined import-closure build and exhaustive axiom audit.
Only `propext`, `Classical.choice`, and `Quot.sound` occur.

The [complete result map](docs/CHAPTER20_FORMALIZATION.md) marks **20.9 as
complete and the other 42 numbered results as open**. The previously
proved foundations below remain available independently.

## Chapter 20: earlier analytical foundations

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
The continuation above supplies the exact harmonic gauge, diagonal
polarization, and local projective-metric obstruction. The uniform
quantitative estimates in 20.3--20.4 and the final capacity construction
remain to be formalized. The theta constructions, advanced moment
bounds, and compact-source dependencies from Chapter 19 are also separate.
The [complete 43-result scope and dependency map](docs/CHAPTER20_FORMALIZATION.md)
states these boundaries for every numbered result.

The two original Chapter 20 audit files select every public non-abbreviation
declaration of the fourteen foundation modules exactly once: **163** in `AuditChapter20Fourier.lean` and **53**
in `AuditChapter20Integral.lean`. The new
`scripts/check_chapter20_coverage.py` enforces this 216-declaration coverage
and rejects admission or additional-axiom commands in these modules.
Both foundation audits passed, allowing only `propext`, `Classical.choice`, and
`Quot.sound`; their complete published-commit integration subsequently passed.
The Gaussian continuation adds `AuditChapter20Gaussian.lean` with 160
declarations, and the holomorphic-gauge continuation adds
`AuditChapter20Holomorphic.lean` with 137. The same coverage gate now
enforces **513 declarations across 40 Chapter 20 modules**.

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

The baseline audit sources name 193 distinct declarations, represented by 246 printed records across 17 audit files; the 53 records of `Audit.lean` duplicate specialized audits. The density-face extension added 61 distinct declarations in two audit files, reaching 254 declarations and 307 printed records. The fiber-topology extension added another 79 declarations in two audits, reaching 333 declarations and 386 printed records. The Chapter 20 foundation extension added 216 public declarations in two audits, reaching 549 distinct declarations and 602 printed records across 23 files, with 52 source modules. The Gaussian-correlation continuation added 160 declarations in one audit and 13 modules, reaching 709 distinct declarations and 762 printed records across 24 files, with 65 source modules. The holomorphic-gauge continuation adds 137 declarations in one audit and 13 modules, bringing the current selection to **846 distinct declarations and 899 printed records across 25 files**, with **78 source modules**. These counts describe formal declarations, not the number or percentage of manuscript theorems.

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

Further manuscript obligations include the general orientation and spectral reductions, remaining sharp finite-distance and fixed-`A` spectral bounds, global observation-image quotient topology, bundle and Chern-class constructions, sharp Gram-noise constants, and the qutrit quotient and related preparation claims. In Chapter 20, the 42 full numbered results other than the completed Lemma 20.9 remain open. In particular this extension does not formalize Theorems 10.1, 13.4, or 15.1 of v4.13. See the [detailed ledger](VERIFICATION.md) for the distinction between these obligations and established results. Historical revision notes in `README_R2.md` are not the current verification ledger.
