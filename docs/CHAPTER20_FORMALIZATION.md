# Chapter 20: formalization scope and dependencies

**All 43 full numbered statements of Chapter 20 remain open.** The current
work proves concrete ingredients, including an explicit finite-radius
Fourier inequality for actual normalized projectors on Euclidean balls
and an elementary admissible Schwartz test with its exact Fourier
transform and exponent. These are substantial parts of the argument, but
they do not yet imply the manuscript's holomorphic capacity theorems.

All fourteen local builds and their combined import-closure build passed.
**Every one of the 216 public non-abbreviation declarations passed the
exhaustive axiom audit**, allowing only `propext`, `Classical.choice`, and
`Quot.sound`. The two audits contain 163 and 53 declarations, respectively.
The [verification package](../verification/2026-12-09-chapter20/manifest.json)
records the exact source snapshot, compiled-module hashes, and complete
local logs. Full integration for the published commit is tracked by the
repository's GitHub Actions workflow. The [verification ledger](../VERIFICATION.md)
separates that gate from the successful local checks and completed parent CI.

The integral version of v4.13 contains **43 numbered results, 20.1--20.43**.
The last result is Corollary 20.43, not an unnumbered consequence of
Theorem 20.42. Both the supplied integral PDF and the TeX agree on this
numbering. The two Chapter 20 input files contain no uses of the preamble's
`\resulthead` macro and hence no additional lettered results.

## Source snapshot

The integral wrapper defines `FullFourier` and inputs the main manuscript.
The main file introduces Section 20 at line 18294 and inputs
`Fourier_results.tex` followed by `Fourier_transfer.tex`. The compact
version instead inputs `Compact_readouts.tex`; it is not the source of the
43-result map below.

These are SHA-256 hashes of the files actually read from the uploaded v4.13
source bundle on 9 December 2026:

| File in source bundle | SHA-256 |
|---|---|
| `Sedenionic_Hopf_Geometry_v4_13.tex` | `56e66912330f19b1aaaa2ee47765f479ae7e26bedc49a60afbde1d75ee1a3044` |
| `Sedenionic_Hopf_Geometry_v4_13_integral.tex` | `134df7daa30204c4a994d8fef2662242ec677cbbf9eb002cfba54e9444ba48fb` |
| `Fourier_results.tex` | `6c9872c8b326bccc7d8781630514083cc4271b441444c7baf3753bce58cc4e78` |
| `Fourier_transfer.tex` | `7de2a95f610887bc9e2e0d78477852a90b2832ad2314b0a1fb4e69d96f5f3adb` |
| `checks/verify_lp33.py` | `d3c182cf0e62a9053cb30c7eae1dfd247fd9a54cc00bda21d7eb10e818b9a5e8` |

Source locations below refer to this snapshot. `R` means
`Fourier_results.tex`, and `T` means `Fourier_transfer.tex`; the number is
the first line of the numbered result. The source bundle is separate from
this Lean repository.

## Concrete core and verification boundary

| Module or work item | Mathematical content | Verification status |
|---|---|---|
| `ExponentialKernel` | Full rank of the actual exponential kernel on finite real grids; impossibility of a finite complex Gram representation on any real interval or positive-dimensional complex Euclidean ball. | Local build successful |
| `FourierPositive` | Fourier inversion, boundedness by the value at zero, and a continuum quadratic-form identity and nonnegativity theorem for the actual Fourier integral and integrable scalar fields. | Local build successful |
| `FourierProjector` | Actual scalar/traceless decomposition of Hermitian trace-one matrices, its integral version, and retention of the scalar contribution by a positive integral kernel. | Local build successful |
| `FourierScaling` | Dilation of an actual Schwartz function, its Fourier scaling formula, and transport of Fourier positivity and the spatial sign condition. | Local build successful |
| `FourierTransfer` | Assembly of the Fourier-positive kernel and scalar trace contribution in the continuum setting. | Local build successful |
| `ProjectiveProjector` | Construction and properties of the actual rank-one projector of a nonzero complex vector. | Local build successful |
| `GaussianFourierTest` | The Gaussian and norm-squared-weighted Gaussian Fourier formulas; the explicit elementary test, positivity, origin ratio, and exact exponent. | Local build successful |
| `GaussianSchwartz` | Actual Gaussian and polynomial-times-Gaussian Schwartz maps, with all derivative and decay conditions proved. | Local build successful |
| `GaussianFourierCertificate` | An explicit radial, real-valued admissible Schwartz witness, including strict Fourier positivity at zero and the exact exponent. | Local build successful |
| `BallAverages` | A uniform local mean-deficit bound implies an eventual bound on energy averages over all sufficiently large Euclidean balls, uniformly in their centers. | Local build successful |
| `BallOverlap` | The actual overlap-volume ratio, its measurability and boundary loss, and a weighted first-moment error estimate. | Local build successful |
| `KernelBallIntegral` | The literal double-integral/overlap-volume identity and its scaled version, with integrability on both sides. | Local build successful |
| `GaussianOverlap` | Integration of a stated Gaussian overlap estimate, with the error confined to the interaction ball. | Local build successful |
| `LocalFourierObstruction` | The explicit finite-radius numerical inequality assembled from actual projectors, a Fourier-positive test, ball geometry, and a stated Gaussian overlap estimate. | Local build successful |

The statuses refer to local checking of the listed source modules. A
combined local build of `ExponentialKernel`, `LocalFourierObstruction`,
and `GaussianFourierCertificate`, including their import closure, also
succeeded. The final integration record must additionally identify the source revision,
the declarations covered by the axiom audit, and the complete build and
CI outcome. A successful local build does not by itself establish all of
those repository-wide claims.

### Exponential kernel

`ExponentialKernel.expMatrix c k` has entries

\[
 E_{ij}=\exp(cij),\qquad 0\le i,j<k.
\]

It is the Vandermonde matrix at the distinct nodes `exp (c * i)` when
`c != 0`. Its determinant is nonzero and its complex rank is `k`. A Gram
matrix of vectors in complex dimension `d` has rank at most `d`, so it
cannot equal this matrix on `d + 1` points.

The declarations `not_finite_exponential_kernel_on_interval` and
`not_finite_flat_kernel_on_disk` place the finite grids inside arbitrary
positive-radius intervals or disks. The latter rules out any finite
coordinate family realizing

\[
 \sum_jG_j(z)\overline{G_j(w)}=e^{\pi z\bar w}
\]

on the whole disk. This proves the kernel-rank obstruction used in the
opening paragraph of Chapter 20. The declaration
`not_finite_flat_kernel_on_ball` restricts a positive-dimensional complex
Euclidean ball to one coordinate line and gives the same obstruction in
every positive complex source dimension. The separate holomorphic polarization
argument connecting an exactly flat projective metric to this kernel
remains open, as do the compactness and averaging arguments for the
capacity defined below.

### Fourier-positive kernels

`FourierPositive.HasNonnegativeFourier` is a condition on Mathlib's
actual Fourier integral with phase `exp (-2 pi i <x, xi>)`. In particular,
it does not define positivity by the desired kernel inequality.

For a Schwartz function `a`, an integrable complex field `f`, and a
sigma-finite spatial measure `mu`, the central identity has the form

\[
 \iint a(x-y)f(y)\overline{f(x)}\,d\mu(x)d\mu(y)
 =\int\widehat a(\xi)
       \left|\int e^{-2\pi i\langle x,\xi\rangle}f(x)\,d\mu(x)\right|^2d\xi.
\]

The frequency integral uses Euclidean volume. Absolute integrability,
Fourier inversion, and Fubini justify the identity for `L1` fields.
Nonnegativity follows when the Fourier transform is real and nonnegative.
The module also derives the pointwise bound `norm (a x) <= (a 0).re`
from inversion.

### Scalar contribution of projectors

`FourierProjector.centered A` is the actual matrix `A - I / d`. For
Hermitian trace-one matrices the trace product splits into `1 / d` and
the sum of entrywise scalar products of their centered parts. The
integrated identity has explicit measurability and integrability
requirements. Positivity on those actual centered entries then yields

\[
 \frac1d\iint K(x,y)\,d\mu(x)d\mu(y)
 \le\iint K(x,y)\operatorname{Re}\operatorname{Tr}(P(x)P(y))
                  \,d\mu(x)d\mu(y).
\]

This matrix result applies to Hermitian trace-one fields. Its connection
to the genuine rank-one projector, the scaled Fourier test, and the
explicit integral comparison is provided by `ProjectiveProjector`,
`FourierScaling`, `GaussianOverlap`, and `LocalFourierObstruction`. The
complex-analytic proof producing the overlap estimate remains separate.

### Actual homogeneous projectors

`ProjectiveProjector.projector u` has entries
`u i * conj (u j) / normSq u`, where `normSq u` is the sum of the
coordinate squared moduli. `normSq_eq_euclidean_norm_sq` identifies this
sum with the squared norm in `EuclideanSpace`, through `WithLp 2`.
It therefore uses the source's Euclidean length rather than the default
supremum norm on a coordinate function type.

The formula is extended by zero at `u = 0`. Its trace-one theorem
explicitly assumes `u != 0`. The module proves Hermitian symmetry,
positivity, idempotence, invariance under nonzero homogeneous rescaling,
the actual normalized inner-product formula for overlaps, and overlap
bounds between zero and one. Measurable coordinate fields have measurable
projector entries; boundedness by one gives integrability on every finite
measure space.

### Ball geometry and averaging

`BallAverages` concerns ordinary measurable functions on the existing
finite-dimensional real inner-product space and its actual Euclidean
balls. For a measurable deficit `0 <= g <= 1`, a lower bound `delta` for
the mean over every fixed-radius ball yields a lower bound on larger
balls with boundary factor `((T-r)/T)^finrank`. The proved
`uniform_energy_upper_bound` is eventual in `T`, uniform in the center,
and gives the corresponding upper bound for the average of `e = 1-g`:
for every positive `epsilon`, all sufficiently large `T` satisfy

\[
 \forall c,\qquad \fint_{B_T(c)}e\le 1-\delta+\varepsilon.
\]

The threshold is independent of `c`. The proof uses integrable ball
indicators, convolution, Fubini, and positive ball volumes. It assumes the
local deficit inequality for the given measurable function; it does not
derive that inequality for a holomorphic map.

`BallOverlap` addresses the separate geometric term
`volume(U intersect (U-h)) / volume(U)` in the Fourier lower bound. For
`m = Module.finrank ℝ V > 0`, `T > 0`, and

\[
 q_T(z)=\frac{|B_T(0)\cap B_T(-z)|}{|B_T(0)|},
\]

it proves measurability, `0 <= q_T <= 1`, and

\[
 0\le1-q_T(z)\le\frac{m\|z\|}{T}.
\]

Consequently, for a real integrable `a` with finite absolute first moment
and `R >= 0`, `weighted_overlap_error` proves

\[
 \left|\int a(v)q_T(Rv)\,dv-\int a(v)\,dv\right|
 \le\frac{mR}{T}\int\|v\|\,|a(v)|\,dv.
\]

`KernelBallIntegral.integral_scaled_kernel_eq_overlap` supplies the exact
identity used with this estimate. For `R > 0`, `U = B_T(0)`, and any real
`L1` kernel,

\[
 \int_{U\times U}a\bigl(R^{-1}(x-y)\bigr)\,dx\,dy
 =R^m\int a(v)|B_T(0)\cap B_T(-Rv)|\,dv.
\]

The change of variables is the measure-preserving map
`(x,y) -> (x-y,y)`, followed by the Euclidean scalar dilation. The module
also proves integrability on each side, before and after scaling. The
overlap is a literal intersection volume, not an auxiliary function with
an assumed identity.

### Explicit finite-radius Fourier inequality

`LocalFourierObstruction.quantitative_fourier_obstruction` is the assembled
integral-comparison step of the proof of 20.5. Let `V` be a nontrivial
finite-dimensional real inner-product space, `m = Module.finrank ℝ V`, `d > 0`,
`R,T > 0`, `epsilon >= 0`, and `U = B_T(0)`. Let `a` be a real-valued
Schwartz function whose actual Fourier transform is real and nonnegative,
and suppose `a(v) <= 0` when `norm v >= 1`. In these formulas `a(v)`
denotes the real part of its complex-valued Lean representation.

Let `G : V -> C^d` be measurable and nonzero almost everywhere on `U`,
and define the actual homogeneous projector

\[
 P(x)=\frac{G(x)G(x)^*}{\|G(x)\|^2},
\]

with the proved zero extension at `G(x) = 0`.

The remaining overlap hypothesis is explicit: for almost every pair in
`U x U` with `norm (x-y) <= R`,

\[
 \operatorname{Re}\operatorname{Tr}(P(x)P(y))
 \le e^{-\pi\|x-y\|^2}+\varepsilon.
\]

Writing

\[
 M_1(a)=\int_V\|v\|\,|a(v)|\,dv,
\]

the conclusion is the numerical inequality

\[
 \boxed{\frac{R^m}{d}
  \left(\widehat a(0)-\frac{mR}{T}M_1(a)\right)
  \le a(0)\left(1+\varepsilon|B_R(0)|\right).}
\]

The first moment is proved finite from Schwartz decay. This statement
assumes neither the lower integral estimate nor the upper integral
estimate. For the actual normalized projector integral

\[
 I=\frac1{|U|}\int_{U\times U}
 a\bigl(R^{-1}(x-y)\bigr)
 \operatorname{Re}\operatorname{Tr}(P(x)P(y))\,dx\,dy,
\]

Fourier positivity, the scalar trace term, and the preceding overlap
identity imply the lower bound appearing on the left of the box.
`GaussianOverlap.projector_integral_upper_bound` proves
`I <= a(0) (1 + epsilon |B_R(0)|)`. The spatial sign condition makes the
kernel nonpositive beyond `R`; the projector overlap is nonnegative.
Inside `R`, the positive part of the kernel is bounded by `a(0)`. The
Gaussian has whole-space integral one, and the error is integrated only
over the interaction ball. Thus its coefficient is `|B_R(0)|`, not the
volume of the full observation ball. The positive volume of `U` is
proved and used when cancelling the normalization.

This theorem has no holomorphic-map hypothesis and concludes no
holomorphic capacity bound. Establishing its explicit overlap hypothesis
from contractivity and a small metric deficit is precisely the missing
geometric input from 20.3--20.4. The proof therefore isolates a concrete
remaining obligation rather than silently assuming the final conclusion.

### Assumptions checked in the core review

The source review of the kernel, scaling, projector, ball, and Gaussian
comparison modules found no use of a nonintegrable Bochner integral's
default value to establish the principal inequalities. `FourierPositive` proves both the
spatial and spectral integrability statements under its `L1` hypothesis.
`FourierProjector` and `FourierTransfer` supply integrability of the trace
integrand from the bounded kernel and integrable entries on a finite
measure space. `KernelBallIntegral` proves the relevant `L1` statements
before changing variables. `GaussianOverlap` proves integrability of its
Gaussian-plus-indicator envelope and uses domination by actual Lebesgue
measure. Finite measures provide the sigma-finiteness needed for Fubini.
The scalar term `I/d` is used with `NeZero d`.

Two additional guards belong to the eventual application. The normalized
integral inequality permits the zero measure, where it is a trivial
inequality. `LocalFourierObstruction` discharges this issue by using a
positive-radius Euclidean ball and proving its volume is positive.
Also, `HasNonnegativeFourier` permits the zero test;
the manuscript separately assumes `fhat(0) > 0`. That strict assumption
and its consequence `f(0) > 0` are required for `B(a)` and the final
positive contradiction margin. The elementary certificate below proves
these strict inequalities for its explicit witness. The finite-radius
inequality itself remains valid for the zero test.

`FourierTransfer.trace_integral_upper_bound` takes an actual overlap
estimate as a hypothesis. `GaussianOverlap` and
`LocalFourierObstruction` derive its quantitative integral consequences;
the holomorphic argument establishing that hypothesis is still Lemma
20.4. All norms in that bridge are the existing Euclidean norms, and the
Fourier phase and Gaussian normalization are consistent throughout. This
review concerns mathematical scope; the final integration and axiom
audit remain separate verification obligations.

## The manuscript's main Fourier bound

The source fixes real Lebesgue measure on `C^n = R^(2n)`, the Fourier
phase `exp (-2 pi i x dot xi)`, and the forms

\[
 \omega_{\rm flat}=\frac i2\sum_jdz_j\wedge d\bar z_j,
 \qquad \omega_{\rm FS}=\frac i{2\pi}\partial\bar\partial\log|G|^2.
\]

For a holomorphic map to `CP^(d-1)`, `M_f` is the actual pullback metric
matrix in this normalization. Contractivity means `M_f <= I`. The energy
is `e_f = trace(M_f) / n`, and the capacity is

\[
 \rho_{n,d}=\sup_f\limsup_{R\to\infty}\sup_a
       \fint_{B_R(a)}e_f.
\]

The supremum is over all contractive entire holomorphic maps. A model
using global nonvanishing homogeneous lifts must prove that it represents
all these maps. The manuscript itself constructs the needed local lift;
it does not assume a Gaussian-normalized lift as an input to Theorem 20.5.

For an admissible test `a`, put

\[
 \mu(a)=\left(\frac{a(0)}{\widehat a(0)}\right)^{1/n},\quad
 B(a)=\frac\pi2\mu(a),\quad Q=d^{1/n}.
\]

Theorem 20.5 asserts, for sufficiently large `d`,

\[
 -\log(1-\rho_{n,d})\le B(a)Q+C_{a,n}\sqrt{Q\log Q}.
\]

Its stronger local assertion is a mean-deficit lower bound on **every**
ball of radius `10 sqrt(n) Q^2`, for **every** admissible map. Constants
are uniform in the map and target dimension. The main open steps are:

1. **Lemma 20.3:** uniform affine charts, analytic continuation of the
   metric coefficients, Taylor/Markov estimates, a local holomorphic lift,
   and removal of the pluriharmonic part by Cauchy--Pompeiu.
2. **Lemma 20.4:** the rectangle/subharmonic maximum-principle argument
   that turns a diagonal norm estimate into a two-point overlap estimate
   at separations of order `sqrt Q`.
3. **Theorem 20.5:** connect the actual holomorphic metric and its deficit
   to a local nonvanishing homogeneous field satisfying the overlap
   hypothesis; choose the scales and error uniformly in the map and
   target dimension; derive the local contradiction and the stated
   logarithmic capacity bound. The numerical integral comparison,
   overlap-volume bound, and measurable-function averaging step are now
   available as separate proved ingredients. Their application to the
   manuscript's supremum and limit quantifiers is still open.

The arithmetic margin in the source is consistent. With
`R^2 = 2(BQ + 1) / pi`, the same integral has the bounds

\[
 I\le a(0)+O(Q^{-3}),\qquad
 I\ge a(0)(1+1/(BQ))^n+O_a(Q^{-3/2}).
\]

The positive term of order `Q^-1` exceeds both errors. This mathematical
check does not provide the missing Lean proofs or replace their uniform
quantifiers.

## Complete numbered-result map

**Every full manuscript result in the following table is currently open.**
The kernel modules above address specific ingredients rather than the
full conclusions of these rows.

| Result | Source label | Location | Full mathematical target |
|---|---|---|---|
| 20.1 | `thm:exactpack32` | R:70 | Exact energy-gap exponents `pi/sqrt(3)`, `pi`, and `2 pi` in complex dimensions 1, 4, and 12. |
| 20.2 | `thm:rms33` | R:106 | Optimal quadratic flatness, including the leading constant `pi mu sqrt(K)`. |
| 20.3 | `lem:lift32` | R:159 | A uniformly controlled holomorphic gauge on a nearly flat ball. |
| 20.4 | `lem:strip32` | R:251 | Polarization and overlap control up to a growing separation. |
| 20.5 | `thm:transfer32` | R:324 | Transfer from an admissible Fourier test to the projective density gap. |
| 20.6 | `prop:eight32` | R:397 | Periodic lower examples from polarized lattices, including E8 and Leech. |
| 20.7 | `prop:hex32` | R:494 | Hexagonal theta curves in every target dimension, with parity-dependent prefactors. |
| 20.8 | `lem:local33` | R:600 | Local reduction of small integrated metric error to a controlled lift and pointwise error. |
| 20.9 | `lem:gauss33` | R:694 | Exact Gaussian correlation and positive frequency representation. |
| 20.10 | `lem:shell33` | R:730 | Frequency cost at the sign change of the Fourier test. |
| 20.11 | `thm:slope33` | R:816 | Sharp lower bound for quadratic error from the Fourier slope. |
| 20.12 | `cor:concentrate33` | R:911 | Quantitative spectral concentration for nearly optimal maps. |
| 20.13 | `thm:mean33` | R:955 | First-moment lower bound of order `Q^(3/2-n) exp(-BQ)`. |
| 20.14 | `thm:restrict33` | R:1070 | Intermediate planar bound of order `d^(3/4) exp(-Bd)`. |
| 20.15 | `cor:restrict33` | R:1260 | Higher-dimensional slicing bound of order `Q^(7/4-n) exp(-BQ)`. |
| 20.16 | `lem:square34` | R:1322 | Fourth-moment estimates for frequency packets on a thin annulus. |
| 20.17 | `thm:damp34` | R:1438 | Planar first-moment bound up to logarithmic factors and the second logarithmic term. |
| 20.18 | `lem:outer34` | R:1461 | Directional testing and damping on a thin annulus. |
| 20.19 | `thm:hopfdamp39` | R:1688 | Higher-dimensional first-moment bound of order `Q^(2-n) exp(-BQ)`. |
| 20.20 | `cor:moment34` | R:1844 | All error moments and the inverse dimension law. |
| 20.21 | `lem:lp32` | R:1930 | A radial planar Fourier certificate whose exponent differs from `pi/sqrt(3)` by less than `10^-100`. |
| 20.22 | `cor:meanbrody32` | R:2044 | The approach to full mean dimension for spaces of Brody curves. |
| 20.23 | `thm:thetaopt33` | R:2106 | Optimal periodic prefactor, localization of near minimizers, and the cost of one missing coordinate. |
| 20.24 | `thm:hexexact33` | R:2378 | Eventual uniqueness of the complete hexagonal optimizer. |
| 20.25 | `thm:rmsperiod34` | R:2549 | Simultaneous minimization of peak and variance, with asymptotic expansion and stability. |
| 20.26 | `thm:singular34` | R:2709 | Sharp quadratic constants for one missing coordinate. |
| 20.27 | `thm:parity34` | R:2885 | Fixed-degree rank thresholds and the parity obstruction. |
| 20.28 | `thm:plateau34` | R:3140 | Uniform leading constant at positive fractions of lost coordinates. |
| 20.29 | `thm:half34` | R:3252 | Exact half-rank reduction, attainment, strict rank monotonicity, and sparse-rank bounds. |
| 20.30 | `cor:gain34` | R:3463 | Quantitative gain from one additional coordinate. |
| 20.31 | `lem:compactSol35` | R:3633 | Compactness and linearization at an exponential scale. |
| 20.32 | `thm:goldenSol35` | R:3685 | Two rank thresholds for one application of the monodromy. |
| 20.33 | `cor:returnSol35` | R:3839 | Exact return after three monodromy applications. |
| 20.34 | `thm:gapSol35` | R:3878 | Explicit bounds for excluded ranks and degrees. |
| 20.35 | `thm:exactGold35` | R:3979 | Exact five-class reduction and the optimal second harmonic. |
| 20.36 | `thm:moment36` | R:4179 | Recovery of branch and coefficient from one determinant reading, with sharp range separation. |
| 20.37 | `cor:gain36` | R:4280 | Normalized metric gain inferred from one scalar reading. |
| 20.38 | `thm:robustSol35` | R:4361 | Stability of the thresholds under approximate monodromy. |
| 20.39 | `thm:squareSol35` | R:4479 | Two iterations, seventh roots of unity, and their rank thresholds. |
| 20.40 | `thm:grid35` | R:4764 | Exact theta-density quadrature and the sharp half-rank detection threshold. |
| 20.41 | `thm:back32` | T:12 | Fourier obstruction on compact sources with exponent at most `2 B(a)`. |
| 20.42 | `thm:torus32` | T:133 | Exact connection-preserving readout exponent on polarized tori. |
| 20.43 | `cor:threshold32` | T:211 | Necessary and attainable coordinate thresholds for bounded absolute error. |

## Dependency map

| Results | Essential dependencies |
|---|---|
| 20.1 | 20.3--20.5; theta constructions 20.6--20.7; sharp Fourier certificates in real dimensions 2, 8, 24. |
| 20.2, 20.12 | Local reduction 20.8, Gaussian correlation 20.9, shell cost 20.10, slope bound 20.11, theta upper examples, Poisson summation, and shortest-shell counts. |
| 20.3--20.5 | Genuine projective maps and pullback metrics; uniform complex-analytic estimates; Fourier positivity; overlap-volume bounds; Fubini and asymptotic optimization. |
| 20.6--20.7 | Polarized lattices and theta sections; reproducing kernels; exact dimension `q^n`; periodic averaging and contraction by rescaling. |
| 20.8--20.11 | Harmonic-map monotonicity for unrestricted maps, local gauges, the actual Bargmann extension, Gaussian Fourier identities, localization, and weighted derivative estimates. |
| 20.13--20.20 | 20.8--20.11 plus Fourier restriction, angular packet geometry, fourth moments, directional damping, and Lp estimates; 20.17 uses the subsequent Lemma 20.18. |
| 20.21 | Explicit rational polynomial certificates, Gaussian--Laguerre Fourier transformation, Schwartz regularity, scaling, and rigorous bounds for pi. |
| 20.22 | 20.17 and 20.7; Tsukamoto's external mean-dimension formula and the translated-disk averaging convention. |
| 20.23--20.25 | Actual theta systems and their Weyl coefficient expansion; optimization over torus modulus and Gram matrix; compactness, strict minimization, and stability. |
| 20.26--20.30 | 20.23--20.25; rank constraints, parity, finite matrix spectral estimates, and constructions attaining the claimed bounds. |
| 20.31--20.34 | Theta/Weyl linearization; the concrete monodromy action and its frequency orbits; 20.33 also uses the exact half-rank theorem 20.29. |
| 20.35--20.39 | 20.31--20.32; finite class reductions, perturbation of actual minima, determinant identities, and approximate or iterated monodromy. |
| 20.40 | Actual theta Fourier series and Poisson summation; exact sampling identities and least singular value; attaining matrices from 20.29. |
| 20.41 | 20.3--20.5 and Chapter 19's local projection, frame-freezing, and exact polarized compact-source kernel estimates. |
| 20.42 | 20.6 and the mechanism of 20.41 on a universal cover; null real-plane realization and restoration of the connection from Chapter 19. |
| 20.43 | 20.41--20.42 and the compact-source dimension law in 19.1. |

In the pinned main TeX, the relevant Chapter 19 inputs are Theorem 19.1
`thm:law32` at line 16702, Lemma 19.2 `lem:jet32` at line 16740,
Theorem 19.4 `thm:split32` at line 16931, Lemma 19.6 `lem:moser32` at
line 17165, and Theorem 19.13 `thm:realrank41` at line 18046. The
readout space and excess functional are defined at the start of Section
19. Thus 20.41--20.43 also require substantial geometry outside Chapter
20.

## The rational calculation for Lemma 20.21

The uploaded `checks/verify_lp33.py` was executed on 9 December 2026 with
Python and python-flint, with bytecode writing disabled. It returned exit
code zero and printed:

```text
Verified degree 167 using 42 hexagonal shells.
Positive coefficients: G(A/B+t) 85/85, H(t) 84/84.
Verified 0 < pi*f(0)/(2*fhat(0)) - pi/sqrt(3) < 10^(-100).
```

The script uses exact integer and rational operations, with no numerical
optimizer or floating-point arithmetic. It constructs the two Laguerre
parity kernels, rechecks their equations on the products independently of
the nullspace solver, checks exact division and coefficient signs, and
compares rational bounds obtained from Machin's identity.

The static mathematical review checked the coefficient transformation,
normalization `S(A/B) = T(A/B)`, signs of the resulting polynomials,
Fourier scaling, and the directions of the two final strict comparisons.
The calculation is reproducible evidence for the arithmetic certificate.
It supplies no Lean proof term and has not been included as a Lean
dependency or trusted oracle.

A complete formalization still needs polynomial witnesses with
kernel-checked identities and inequalities, the Gaussian--Laguerre
Fourier theorem, Schwartz membership, and the pi bounds. Nullity one is
not needed for the existence conclusion if explicit suitable vectors are
provided and verified directly.

This single certificate yields an interval of width less than `10^-100`
for the planar exponent. It does not imply the exact equality in 20.1.
That equality uses a sharp certificate, or would require a separately
proved family with error tending to zero.

## External sharp planar certificate

The manuscript cites `openai/math` at the pinned revision
`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`:

- [Paper and supporting files](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026).
- [Proof source: OAI/Analysis/PlanarPacking/Main.lean](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/PlanarPacking/Main.lean).
- [Formalization scope: lean/docs/090.md](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/090.md).

The named declaration is `OAI.sharp_fourier_certificate`. The required
statement supplies a radial Schwartz function on the real Euclidean
plane with `fhat(0) = 1`, `f(0) = 2 / sqrt(3)`, real nonnegative Fourier
transform, and `f(x) <= 0` for `norm x >= 1`. Uniqueness of equality
packings is not needed for 20.1.

**There is no local build or axiom-audit verification of this external
proof recorded here.** Its toolchain is Lean **4.34.1**, whereas this
repository is pinned to Lean **4.19.0** and Mathlib v4.19.0. Reuse requires
an explicit compatible import or port and an audit of the actual proof's
transitive dependencies. A citation, a scope note, or the comparator's
statement file is insufficient. Comparator statement files with `sorry`
are specifications, not the proof module to import.

The sharp E8 and Leech Fourier inputs and the external mean-dimension
formula are separate obligations as well. Their use in the manuscript
does not make them formal assumptions available without proof in this
repository.

## Elementary admissible Schwartz certificate

The unnumbered elementary test immediately after 20.5, at R:384--388, is
now implemented as a concrete Schwartz witness. This result is distinct
from the 43 numbered statements, all of which remain open.

For `s > 0` and real dimension `2n`,
`GaussianFourierTest.fourier_elementaryTest` proves the literal Fourier
identity

\[
 a_s(x)=(1-|x|^2)e^{-\pi s|x|^2},\qquad
 \widehat a_s(\xi)=s^{-n}e^{-\pi|\xi|^2/s}
       \left(1-\frac n{\pi s}+\frac{|\xi|^2}{s^2}\right).
\]

The weighted Gaussian transform is obtained by differentiating the
actual Fourier integral in the Gaussian parameter. The proof supplies
an integrable dominating function on a neighborhood of that parameter;
the weighted transform is not an assumed formula. `GaussianSchwartz`
constructs the corresponding Schwartz maps by proving smoothness and
all derivative decay bounds, including the polynomial factor.

For `n > 0` and `Module.finrank ℝ V = 2*n`,
`GaussianFourierCertificate.elementary n` is the actual Schwartz function

\[
 a_n(x)=(1-\|x\|^2)e^{-(n+1)\|x\|^2},\qquad
 s_n=\frac{n+1}{\pi}.
\]

`elementary_apply` and `elementary_coe` identify it with the function in
the Fourier calculation. It is real, radial, even, nonpositive for
`norm x >= 1`, and has `a_n(0) = 1`. Its Fourier transform is real and
strictly positive at every frequency. In particular,

\[
 \widehat a_n(0)=\frac{s_n^{-n}}{n+1}>0,\qquad
 \frac{a_n(0)}{\widehat a_n(0)}=(n+1)s_n^n.
\]

The declaration `exists_elementary_certificate` assembles an existential
witness in `SchwartzMap V ℂ` with these admissibility properties and the
exact exponent identity

\[
 B(a_n)=\frac\pi2
  \left(\frac{a_n(0)}{\widehat a_n(0)}\right)^{1/n}
  =\frac{(n+1)^{1+1/n}}2.
\]

`elementary_exponent_one` gives `B = 2` in complex dimension one.
`twice_elementary_exponent_five` gives `2B = 6^(6/5)` in complex
dimension five. The latter is a calculation of the test constant; the
compact-source transfer theorem 20.41 is still open. This elementary
certificate neither verifies the degree-167 construction in 20.21 nor
supplies the sharp Fourier inputs required by 20.1.

## Remaining analytic and geometric targets

Lemma 20.9 remains an independent analytic target once `F` is defined by
the actual compactly supported Bargmann integral from R:669--674. Its
correlation identity may be approached by Gaussian integration and
Fubini, avoiding an assumed contour-translation formula. The Fourier
transform defining `D`, the matrix `p`, and all integrability conditions
must be established for that actual `F`. Proving the identity only for a
constant lift would leave the lemma's stated generality open. The
Gaussian and polynomial-Gaussian transform calculations above do not
prove this general Bargmann correlation theorem.

The theta constructions and optimizer results in 20.6--20.7 and
20.23--20.40 require actual theta sections, their Fourier/Weyl expansions,
and the stated rank or modulus optimizations. The advanced moment chain
20.8--20.20 still requires its metric reduction, Gaussian correlation,
shell, restriction, packet, and damping estimates. The compact-source
results 20.41--20.43 retain the Chapter 19 dependencies listed above,
including the polarized kernel, frame freezing, connection restoration,
and dimension law. The elementary certificate and finite-radius
inequality do not remove these obligations.

The mathematical review found no contradiction in the selected
20.3--20.5 mechanism or the 20.21 construction. It did not independently
validate every proof of the remaining 39 numbered results. Completion
claims must continue to refer to precise Lean declarations and their
verified mathematical domains.
