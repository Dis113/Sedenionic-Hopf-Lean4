# Sedenionic Hopf Geometry — Lean 4 formalization

[![Lean 4 verification](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml)

This repository formalizes selected results from *Sedenionic Hopf Geometry*, using explicit real coordinates, actual Mathlib matrices, and Lean proofs. The original algebraic baseline follows version 1.8. The extensions for **version 4.13** cover Theorem 3.1, the critical-source-locus assertion of Corollary 3.2, Theorem 6.2, and the compatible-state part of Corollary 6.3. The Chapter 20 proofs cover **Lemmas 20.3, 20.4, 20.8, 20.9, 20.10, 20.16 and 20.18, Theorems 20.2, 20.5, 20.11, 20.13, 20.14 and 20.17, Propositions 20.6 and 20.7, and Corollaries 20.9a, 20.12 and 20.15** of version 4.15. The proofs of **Theorem 20.19, Corollary 20.20, Lemma 20.21 and Corollary 20.21a** follow version 4.17, pp. 290–296. These results connect a local metric deficit to a global capacity bound and construct periodic competitors in the opposite direction. The project uses **Lean 4.19.0** and the dependencies pinned in `lake-manifest.json`.

The [Chapter 20 map](docs/CHAPTER20_FORMALIZATION.md) lists the 43 original results and four lettered additions in version 4.15. **Twenty-two of the 47 are proved under their stated hypotheses.** The sharp rate and inverse laws in 20.20 use the sharp planar Fourier test of 20.1. The two-sided estimate in 20.2 and the concentration estimate in 20.12 use sharp radial Fourier tests. All three lower bounds on the liminf in 20.1 are established. The matching upper bounds still need sharp Fourier tests.

The current selection comprises **3,274 distinct declarations in 671 source modules** with **3,327 records in 63 audits**. The Chapter 20 audits select **2,941 public declarations in 633 modules**. See the [verification ledger](VERIFICATION.md), [local evidence for the degree-167 certificate](verification/2026-12-12-polynomial-witness/manifest.json) and [GitHub Actions](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml) for the separate checks.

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
| Chapter 20, Theorem 20.2 | Optimal quadratic error in complex dimensions 1, 4 and 12 under the sharp radial Fourier inputs. The upper bounds and all three shortest-shell counts are unconditional. |
| Chapter 20, Lemma 20.4 | An explicit growing-separation estimate, valid already for `Q ≥ 4` and `0 < 8A ≤ Q²`, with an affine dependence on the input prefactor. |
| Chapter 20, Theorem 20.5 | A strict local lower bound on every mean deficit at the prescribed radius and a quantitative capacity gap. The global estimate extends to all positive target dimensions after increasing its correction constant. |
| Chapter 20, Lemma 20.8 | All three local input conditions imply a nonvanishing holomorphic lift and a uniform Hilbert–Schmidt metric bound. The actual map only needs to be holomorphic on the given ball. |
| Chapter 20, Lemma 20.9 | Both exact Gaussian correlation identities for the actual compactly supported Bargmann integral; actual spectral square integrability; the sharp total integral bound; and a quantitative, dimension-independent-in-the-target version of the contextual window bound. |
| Chapter 20, exact-flat obstruction | No holomorphic map from a positive-radius ball in positive complex dimension to a finite-dimensional projective space has the Euclidean flat Fubini--Study metric throughout the ball. Holomorphicity and the metric are defined by actual local lifts, proved equivalent to normalized affine-chart lifts, and the metric is proved independent of the representative. |
| Chapter 20, constructive gauge and Cauchy estimates | The fixed-circle Cauchy error is at most `2 * R * epsilon` at every interior point. Finite polydisk iteration gives `4 * R * (2^n - 1) * eta`, with holomorphicity proved from continuous boundary data. The actual Wirtinger covector and mixed Hessian feed the constructed radial gauge. |
| Chapter 20, pointwise metric deficit to Gaussian lift | Given a nonzero analytic lift on a neighborhood of the closed polydisk of radius `2*R`, a contractive Fubini--Study metric and normalized pointwise deficit at most `epsilon`, the constructed nonzero holomorphic lift represents the same projective map and has log-norm error at most `16*pi*n^2*(2^n-1)*R^2*epsilon` on the Euclidean ball of radius `R`. |
| Chapter 20, initial analytic homogeneous lift | From actual local holomorphic representatives and contractivity, a finite product of intrinsic projectors constructs a smooth nonzero frame; the actual closed Dolbeault form is solved by coordinate Cauchy--Green integrals, giving an analytic nonzero lift near every prescribed closed polydisk. |
| Chapter 20, uniform mean-to-pointwise deficit | The original normalized mean deficit at most `exp(-b*Q)` on the ball of radius `10*sqrt(n)*Q^2` implies pointwise deficit at most `exp(-a*Q)` on the required inner region for every fixed `0 < a < b`, uniformly in the target dimension and map. |
| Chapter 20, Lemma 20.3 | The original mean-deficit condition gives a nonvanishing holomorphic lift with log-norm error at most `C Q^(6n+4) exp(-bQ)`, uniformly in `d ≥ 1`, the map and `0 < b ≤ B`. For fixed `0 < a < b` the same lift also satisfies the bound `exp(-aQ)` for large `d`. |
| Chapter 20, Corollary 20.9a | The exact integrated matrix identity, both equality cases, a lower bound using the actual matrix rank and the improved window bounds `(4λ³)^n M⁴ V² ≤ 32^n M⁴ V²`. |
| Chapter 20, Lemma 20.10 | Lower bound on the normalized mass of the frequency shell. The same coefficient works for all polynomial input losses. A second statement applies directly to all three hypotheses of Lemma 20.8. |
| Chapter 20, Theorem 20.11 | The radial Fourier slope gives the local lower bound for quadratic metric error on every ball of radius Q³ and the global lower limit for the optimal quadratic cost. |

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

## From the mean deficit to the capacity gap

[Chapter20Polarization](SedenionicHopf/Chapter20Polarization.lean) turns the log-norm estimate into a two-point projector estimate by applying the maximum-modulus principle to a holomorphic function on a rectangle. The quadratic correction to the barrier costs at most one in the exponent on its imaginary axis.

[Chapter20FourierTransfer.theorem_20_5](SedenionicHopf/Chapter20FourierTransfer.lean) uses the actual translated-ball capacity. For a real Schwartz test with nonnegative Fourier transform, strictly positive Fourier value at zero and nonpositive values outside the unit ball, put

$$
 Q=d^{1/n},\qquad B=\frac{\pi}{2}
 \left(\frac{a(0)}{\widehat a(0)}\right)^{1/n},\qquad
 M=1+\sqrt{4(B+1)(7n+8)}.
$$

For every sufficiently large $d$, the proof gives

$$
 -\log(1-\rho_{n,d})\le A=BQ+M\sqrt{Q\log Q}.
$$

At those dimensions every contractive entire holomorphic map has mean deficit **strictly greater** than $e^{-A}$ on **every** ball of radius $10\sqrt n\,Q^2$. The dimension threshold depends on the source dimension and test. It is chosen before the map and center.

[Chapter20CapacityBounds](SedenionicHopf/Chapter20CapacityBounds.lean) proves $\rho_{n,d}<1$ in all positive dimensions. The global estimate extends to all $d\ge1$ with a possibly larger correction constant. The elementary test bounds the normalized limsup by $(n+1)^{1+1/n}/2$, in particular by $2$ in the plane.

[SharpRateReduction](SedenionicHopf/SharpRateReduction.lean) proves convergence when a matching Fourier test and a lattice estimate at $q=\lfloor Q\rfloor$ are supplied. The lattice estimates have now been proved.

## Local reduction on an open ball

[Lemma 20.8](SedenionicHopf/Chapter20LocalReduction.lean) works with
$T=Q^2$ and $U=B_{20\sqrt n T}$. The [input conditions](SedenionicHopf/LocalMetricInput.lean)
are a small root mean square Hilbert–Schmidt discrepancy, or a small
mean absolute energy deficit under contractivity or in dimension one.

For input at most $A Q^p e^{-BQ}$, Lean proves two bounds on $B_T$.

$$
\begin{aligned}
\|M_f-I\|_{\rm HS} &\le C Q^{p+6n} e^{-BQ},\\
\left|\log\|G(z)\|^2-\pi\|z\|^2\right| &\le C Q^{p+6n+4} e^{-BQ}.
\end{aligned}
$$

The constant is independent of the map, target dimension and polynomial
degree. The threshold may depend on the degree. The proof of
`uniform` allows an independent real scale $Q$. The theorem
`lemma_20_8` specializes to $Q=d^{1/n}$.

## Gaussian localization and Lemma 20.10

[Chapter20Localization.localization](SedenionicHopf/Chapter20Localization.lean)
starts with the metric error on the original ball of radius $Q^3$.
A single translated center has the required weighted mean and local
metric control. The corresponding lift $G$ admits an entire Bargmann
approximation $F$ on the half ball. For $Q=d^{1/n}$, $S=\kappa Q^{3/2}$
and $T=Q^2$, the trace density satisfies

$$
b=W+W\theta v+e,\qquad
\max(\lVert e\rVert_1,\lVert e\rVert_2)\le Q^{-j}e^{-BQ}
$$

for every fixed natural number $j$ and all sufficiently large $d$.
The [chapter map](docs/CHAPTER20_FORMALIZATION.md) gives the constants
and the weaker rate condition sufficient for this step.

The [low-frequency estimate](SedenionicHopf/Chapter20LowFrequency.lean)
bounds the normalized, exponentially weighted Fourier mass on $s\le R^2/2$
by $1+(2^n+1)/(\kappa^2Q^3)$ for large $Q$. The
[convolution estimate](SedenionicHopf/GaussianCorrectionMass.lean)
controls a second error in Lemma 20.10.

For $R^2=\mu Q+t$ with fixed $t>0$, $s=\lVert\xi\rVert^2/\lambda^2$ and
a radial admissible test with profile $a$,
[Chapter20Shell.lemma_20_10](SedenionicHopf/Chapter20Shell.lean) proves

$$
\frac{n a(0)t-L/Q}{R^2}
\le \frac1V\int_{R^2/2\le s\le R^2}
a_+(\sqrt{s}/R) e^{\pi\lambda s}|\widehat b(\xi)|^2\,d\xi.
$$

The proof obtains the scalar lower bound by Fourier positivity of each
entry of the traceless remainder. [ShellCost.uniform](SedenionicHopf/ShellCost.lean)
also treats a nonradial test at the rotated frequency.

At $t=1/\pi$, [Chapter20CenteredEnergy.centered](SedenionicHopf/Chapter20CenteredEnergy.lean)
gives the spectral lower bound in the proof of 20.11 at the same center
as the weighted quadratic metric bound.

## The quadratic slope bound

[Chapter20WindowDerivative.windowder33](SedenionicHopf/Chapter20WindowDerivative.lean)
bounds the annular Fourier norm by the weighted Hilbert–Schmidt error
with relative loss $O(Q^{-3/2})$. Its version `uniform` allows any fixed
power $Q^{-j}$ in the additive remainder.

For a radial admissible test with profile $a$, $a(1)=0$ and $a'(1)<0$,
[Chapter20Slope.theorem_20_11](SedenionicHopf/Chapter20Slope.lean) gives

$$
\liminf_{d\to\infty}\frac{\mathcal E_{n,d}}{Qe^{-BQ}}
\ge L,\qquad L=\pi\mu\sqrt{\frac{2n a(0)}{-a'(1)}}.
$$

The same proof gives $E\ge (L-F/Q)Qe^{-BQ}$ on every ball of radius
$Q^3$ for sufficiently large $d$. The threshold and $F$ are uniform in
the center and the holomorphic map. No contractivity is needed.

## Optimal quadratic flatness and spectral concentration

For a sharp radial Fourier test on a covolume-one lattice,
[LatticeKissing.kissing33](SedenionicHopf/LatticeKissing.lean) proves
$K a'(1)=-2n a(0)$ where $K$ counts the shortest nonzero vectors.
The [lower bound in Theorem 20.2](SedenionicHopf/Chapter20QuadraticLower.lean)
therefore has coefficient $\pi\mu\sqrt K$ for both the local and global
quadratic errors. Lean verifies $K=6$ in the plane, $K=240$ for $E_8$
and [$K=196560$ for the Leech lattice](SedenionicHopf/LeechShell.lean).

[Theorem 20.2](SedenionicHopf/Chapter20Quadratic.lean) gives
$$
\left|\frac{\mathcal E_{n,q^n}}{q e^{-Bq}}-\pi\mu\sqrt K\right|\le \frac Cq,
\qquad B=\frac{\pi\mu}{2},
$$
for all sufficiently large positive integers $q$. In the plane the leading
coefficient is $2\sqrt2\,\pi$ through every integer target size.
The lower estimate uses the sharp radial tests of the manuscript.
The [theta upper bound](SedenionicHopf/QuadraticUpper.lean) needs no such
input. It extends to arbitrary large $d$ with $q=\lfloor d^{1/n}\rfloor$
by isometric inclusion of the target.

[Corollary 20.12](SedenionicHopf/Chapter20Concentration.lean) proves
quantitative spectral concentration under the same Fourier hypotheses.
If the quadratic error is at most $(1+\delta)\pi\mu\sqrt K Q e^{-BQ}$
with $0\le\delta\le1$, a single centered lift works for all widths
$0<\eta\le1$. The normalized mass of the band
$|\lVert\xi\rVert^2-\mu Q|<\eta$ differs from one by at most
$C(\delta+Q^{-1})/\eta^2$. The theorem `shrinking_bands` gives the
corresponding limit for sequences of maps and widths.

## Theorem 20.13 and the first moment

[Theorem 20.13](SedenionicHopf/Chapter20Mean.lean) gives a positive constant
$c_{a,n}$ for every admissible Fourier test in complex dimension $n\ge 1$.
For all sufficiently large $d$, with $Q=d^{1/n}$, it proves

$$
\frac{1}{|B|}\int_B (1-e_f)\ge c_{a,n} Q^{3/2-n} e^{-B(a)Q},
\qquad
1-\rho_{n,d}\ge c_{a,n} Q^{3/2-n} e^{-B(a)Q}.
$$

The first inequality holds for every open ball $B$ of radius $Q^3$
and every holomorphic map contractive there. The dimension threshold
is fixed before the choice of ball and map.

[Equation `smoothL133`](SedenionicHopf/Chapter20MeanWindow.lean) bounds
the $L^1$ norm of the filtered difference between the Bargmann trace
and the Gaussian by the weighted metric deficit, with an error of
order $Q^{-j} e^{-BQ}$ for each fixed $j$. The constants work for
every $j$ once the threshold is adjusted.

[The centered estimate](SedenionicHopf/Chapter20FirstMoment.lean)
also gives a lower bound for the first spectral moment on the shell.
Both inequalities use the same lift, and the Fourier test may be
nonradial.

[Equation `patch33`](SedenionicHopf/Chapter20Patch.lean) bounds the
integrated matrix in operator norm by a constant and the integral of
the trace overlap over two balls by $K R^{2n}$. Both estimates are
uniform in the centers and target dimension for fixed $C_0,H>0$,
ball radius $C_0R$ and $0<R^2\le HQ$. The proof uses local Gaussian
decay from Lemma 20.4 and a Schur estimate.

[The weighted correlation estimate](SedenionicHopf/Chapter20WeightedCorrelation.lean)
gives the first of the two integrals needed for `dual33` for every
integer $M>2n$. [The inverse kernel](SedenionicHopf/Chapter20DualKernel.lean)
has complementary weighted square integral at most $C_M R^{2n-2}$.
[Reconstruction and the two bounds](SedenionicHopf/Chapter20Dual.lean)
give $\lVert\Psi\rVert_\infty\le C R^{2n-1}$.
The [lower](SedenionicHopf/MeanPairLower.lean) and
[upper](SedenionicHopf/MeanPairUpper.lean) estimates on the same pairing
give the local result. [Averaging](SedenionicHopf/MeanScalarTransfer.lean)
then transfers it to capacity.

## Theorem 20.14 and the planar mean deficit

[Theorem 20.14](SedenionicHopf/Chapter20Planar.lean) gives a common lower
bound on the capacity gap and on the mean deficit in every disk of radius
$d^3$. For each admissible real planar Fourier test $a$, there is a
constant $c_a>0$ such that for all sufficiently large $d$,

$$
1-\rho_{1,d}\ge c_a d^{3/4}e^{-B(a)d}.
$$

The proof allows nonradial tests. The explicit Gaussian test gives $B=2$
unconditionally. The specialization $B=\pi/\sqrt3$ takes the sharp planar
test of 20.1 as a hypothesis.

### The restriction estimate

[Equation `restrict33`](SedenionicHopf/Chapter20Restriction.lean) holds in every
real two-dimensional inner product space with its Euclidean volume.
For $s=\lVert\xi\rVert^2/\lambda^2$, write $A_j^+=\{j-10\le R^2-s\le j+11\}$
and $E_L=\{s>R^2+L\}$. For $R\ge10$, $1\le\lambda\le2$,
$0\le j\le R^2/2$ and $20\le L\le R^2/4$, Lean proves

$$
\int_{A_j^+} |\widehat w|^2
\le 640000\,\frac{\sqrt{1+j+L}}{R}\lVert w\rVert_1^2
+32\int_{E_L}|\widehat w|^2.
$$

The result includes all Schwartz functions and extends to integrable
functions with square-integrable Fourier transform. The constants are
explicit and no sharpness claim is made.

The [global patch estimate](SedenionicHopf/Chapter20GlobalPatch.lean)
bounds the deconvolved mass by a constant times the window volume.
The [localized estimate](SedenionicHopf/Chapter20LocalCap.lean) uses a
frequency shift of the windowed correlation to bound each enlarged band,
uniformly in the center. Together with [Gaussian averaging](SedenionicHopf/RestrictGaussianAverage.lean)
and [the annular sum](SedenionicHopf/Chapter20Need.lean), these bounds supply
both inputs of [the transfer](SedenionicHopf/Chapter20RestrictionTransfer.lean).

## Corollary 20.15 and higher-dimensional slices

[Corollary 20.15](SedenionicHopf/Chapter20Slicing.lean) gives the following
bound for each positive complex dimension $n$, each admissible real
Fourier test $a$ and all sufficiently large $d$. Put $Q=d^{1/n}$. Then

$$
1-\rho_{n,d}\ge c_{a,n}\,Q^{7/4-n}e^{-B(a)Q}.
$$

The same constant works for the mean deficit on every ball of radius
$Q^3$. This improves the polynomial factor of 20.13 by $Q^{1/4}$.
The Gaussian certificate gives the unconditional exponent
$B=(n+1)^{1+1/n}/2$.

The [sliced restriction estimate](SedenionicHopf/Chapter20SliceRestriction.lean)
uses a finite family of complex lines. Averaging over their translates
costs $R^{2n-2}$ on the planar L¹ term. The exterior term stays uniform
in $R$. [Summing the bands](SedenionicHopf/SliceSum.lean) then gives the
claimed power of $Q$.

## Lemma 20.16 and the fourth moment of a thin annulus

[The packet estimates](SedenionicHopf/Chapter20Packet.lean) hold uniformly
in the plane for smooth multipliers on caps of radial width $O(1/R)$
and bounded transverse width. Write $u_i=\mathcal F^{-1}(m_iD)$,
$V=S^2/2$ and $v_i=|u_i|^2$. For directions separated by at least
$c/R$ in chord length the estimates give

$$
\int\sum_i v_i\le CV,\qquad
\int\left(\sum_i v_i\right)^2\le CV\log(2R),\qquad
\int\left|\sum_i u_i\right|^4\le CV\log(2R).
$$

The middle estimate also holds after [averaging each energy](SedenionicHopf/PacketAverage.lean)
against a nonnegative kernel dominated by a constant times its tube.
The [proof guide](docs/CHAPTER20_FORMALIZATION.md) describes the displaced
endpoints, angular summation and Fourier support argument.

## Lemma 20.18 and directional testing

[The directional estimate](SedenionicHopf/Chapter20Directional.lean)
controls the pairing with a sum of planar packets. Write $L=\log(2R)$
and $\eta=V^{-1/p}\|f\|_p$. Under the packet energy, tube and Fourier
tail bounds in the [chapter map](docs/CHAPTER20_FORMALIZATION.md),
for every $A>0$,

$$
\frac1V\left|\int f\,\overline{\sum_i a_i}\right|
\le K\left(LA(\eta/A)^{p/2}+\left[L(\eta/A)^p\right]^{1/4}\right).
$$

The same constant works for $1\le p\le2$. The proof constructs the
[directional projections](SedenionicHopf/OuterProjection.lean) on complex
$L^2$ and proves the [Fourier support of the exponential correction](SedenionicHopf/OuterProjectionExp.lean).
[The optimized annular test](SedenionicHopf/Chapter20DampedTest.lean)
bounds the normalized mass of a covered band by $C\sqrt{L}\,\eta^{1/3}$
at $p=1$.

## Theorem 20.17 and the planar mean deficit

[Theorem 20.17](SedenionicHopf/Chapter20Damping.lean) applies this estimate to
the centered bands. For each admissible planar test $a$, all sufficiently
large $d$, every disk $U$ of radius $d^3$ and every holomorphic map from
$U$ to $\mathbb{CP}^{d-1}$, it gives

$$
\frac{1}{|U|}\int_U |1-e_f| \ge c_a \frac{d}{(\log d)^{3/2}}e^{-B(a)d}.
$$

For contractive maps the same bound holds for the mean deficit and
the capacity gap $1-\rho_{1,d}$. The explicit Gaussian test gives
$B(a)=2$. With the sharp planar Fourier input of 20.1, `second34`
gives $-\log(1-\rho_{1,d})=\pi d/\sqrt{3}-\log d+O(\log\log d)$.
The [proof guide](docs/CHAPTER20_FORMALIZATION.md) explains where
this additional hypothesis enters.

## Theorem 20.19 and the higher-dimensional first moment

[Chapter20HopfDamping.theorem_20_19](SedenionicHopf/Chapter20HopfDamping.lean)
proves (20.43) of version 4.17. Fix an admissible Schwartz test $a$ on
$\mathbb C^n$, $n\ge 2$, and write $Q=d^{1/n}$. For all sufficiently
large $d$, one constant $c_{a,n}>0$ gives both estimates

$$
\operatorname{meanDeficit}_{z,Q^3}(f) \ge c_{a,n} Q^{2-n} e^{-B(a)Q},
\qquad 1-\rho_{n,d}\ge c_{a,n} Q^{2-n} e^{-B(a)Q}.
$$

The local estimate holds for every center $z$ and every contractive
holomorphic map on that ball. The declaration `elementary` supplies
the Gaussian certificate and the explicit exponent $(n+1)^{1+1/n}/2$.
The general theorem allows nonradial tests.

### From Hopf circles to the first moment

In complex dimension $n\ge2$, the
[Hopf directions and packets](SedenionicHopf/Chapter20HopfDirections.lean)
use $O_n(R^{2n-2})$ complex lines. Each Hopf circle contributes
between $R$ and $288R$ phases. The same directions cover all thin bands
at the chosen scale. Lean proves bounded overlap of the caps and
endpoint balls and the summed half-space estimate. The
[shifted tube theorem](SedenionicHopf/Chapter20ShiftedTubes.lean)
proves both estimates in `hopfpack39` for the same centered packets,

$$
\sum_\nu\|a_\nu\|_2^2\le C V,\qquad
\int\Big(\sum_\nu P_\nu*|a_\nu|^2\Big)^2\le C' R^{2n-2} V.
$$

The [spherical tree](SedenionicHopf/Chapter20SphereTree.lean) advances
the argument on p. 292 of version 4.17. For parent side length $h$ and
$m=2n$, the same occupied children satisfy

$$
\|F_h\|_2^2\le C V,\qquad
\|S_{h,y}\|_2^2\le C_m (1/h)^{m-2}\|H_y\|_2^2.
$$

For each fixed real input $H_y$, the pointwise estimate telescopes from
one root to the sampled directions. The sum of the scale weights is
$O_n(R^{n-1})$. The [integrated estimate](SedenionicHopf/Chapter20SphereDamping.lean)
then controls the damped pairing. The [correction](SedenionicHopf/SphereAnnulus.lean)
uses a weight constant on each line parallel to its packet direction.
This gives the [annular bound](SedenionicHopf/Chapter20SphereAnnulus.lean)
$C(R^{2n-2}\epsilon_j)^{1/3}$ after division by $V$. Summing over the
bands and applying the [scalar transfer](SedenionicHopf/SphereTransfer.lean)
gives the polynomial factor $Q^{2-n}$. The [chapter map](docs/CHAPTER20_FORMALIZATION.md)
records all hypotheses and the exact role of the two packet estimates.

## Corollary 20.20 and the least planar dimension

[Chapter20Moments.corollary_20_20](SedenionicHopf/Chapter20Moments.lean)
proves (20.45) and both inverse dimension laws. Under the sharp planar
Fourier test of 20.1, let $B=\pi/\sqrt{3}$. For each $1\le p\le\infty$
and all sufficiently large $d$,

$$
c_p\frac{d e^{-Bd}}{(\log d)^{\gamma_p}}
\le E_p(d)\le C d e^{-Bd}.
$$

The loss exponent is $1/p+1/2$ below $4/3$, $1/p-1/2$ from $4/3$
through $2$, and zero above $2$. These are bounds on the possible
loss. The proof uses an ordinary supremum at infinity and a common
upper constant. For $U=\log(1/\varepsilon)$ the least positive
dimension achieving tolerance $\varepsilon$ is
$(U+\log U)/B+O(\log\log U)$ for both the moment error and the
capacity gap. For $E_p$ with $p\ge 2$ the remainder is $O(1)$.

The [theta upper bound](SedenionicHopf/MomentTheta.lean), the
[Gaussian lower bound with exponent 2](SedenionicHopf/MomentLower.lean)
and [existence of both minima](SedenionicHopf/MomentMinimum.lean)
hold independently of the sharp certificate. The [proof map](docs/CHAPTER20_FORMALIZATION.md)
tracks the normalization and the two different annular inequalities.

## Rational planar test in 20.21 and 20.21a

[CertWitness.witness](SedenionicHopf/CertWitness.lean) proves
`Chapter20Rational.Witness`. The kernel checks the Laguerre parities,
the polynomial division, the coefficient signs and the integer identity
that determines the origin ratio. [Chapter20Certificate.realization](SedenionicHopf/Chapter20Certificate.lean)
gives both polynomials of degree 167, the normalized radial Schwartz
test $f$, its Fourier transform and the following bound for that test.

$$
\tau=\frac{\pi f(0)}{2\widehat f(0)}=\frac{G(0)}{4BH(0)},\qquad
61898611961983657065640 < 10^{124}(\tau-\pi/\sqrt3)
< 61898611961983657065641.
$$

The error is positive and less than $6.19\cdot 10^{-102}$. The
[chapter map](docs/CHAPTER20_FORMALIZATION.md) explains the resulting
planar rate interval and why 20.1 still requires a sharp Fourier test.

To reproduce the four numerical input files independently, run the
following command with Python 3, a C++17 compiler and GMP development
libraries. The Lean build uses the checked-in inputs directly.

```bash
python3 scripts/rational_width/generate.py --vectors SedenionicHopf/RationalDigits.lean
```

## Periodic competitors and sharp rates

[Proposition 20.6](SedenionicHopf/Chapter20SpecialLattices.lean) proves
$1-\rho_{n,d}\le C_\Lambda q\exp(-\pi\mu_\Lambda q/2)$
for every positive target dimension, where $q=\lfloor d^{1/n}\rfloor$.
The explicit real bases in dimensions eight and 24 have covolume one,
integral imaginary pairings and attained squared minima two and four.

[Proposition 20.7](SedenionicHopf/Chapter20Hexagonal.lean) constructs
doubly periodic projective curves with mean energy
$1-c_d d r_d+O(d^2 r_d^2)$ where $r_d=\exp(-\pi d/\sqrt3)$.
The coefficient is $2\sqrt3\pi$ for even $d$ and $4\sqrt3\pi$ for odd $d$.
The asymptotic equality concerns the exhibited curves. The capacity gap
satisfies the resulting upper bound.

[Chapter20SharpRates](SedenionicHopf/Chapter20SharpRates.lean) proves
the lower bounds $\pi/\sqrt3$, $\pi$, and $2\pi$ on the liminf in complex dimensions 1, 4 and 12.
The three limit equalities remain conditional on the corresponding Fourier
tests. The unconditional planar estimate in 20.21a gives a strict upper
bound for the limsup with a small positive excess.

## Exact lift and matrix mass in Chapter 20

* [Chapter20ExactLift.lean](SedenionicHopf/Chapter20ExactLift.lean) proves `lemma_20_3_exact` for all positive target dimensions and `lemma_20_3` with both error bounds on one lift. An integral estimate for polynomials on a ball permits the Taylor order to grow with $Q=d^{1/n}$. This keeps the original exponential rate.
* [Chapter20MatrixMass.lean](SedenionicHopf/Chapter20MatrixMass.lean) proves `corollary_20_9a_complex` on $\mathbb C^n$. For matrix mass $C$, trace $m$, energy $I=\int |D|^2$, and rank $r$, the proof gives

$$
 I=\lambda^n\operatorname{Tr}(C^2),\qquad
 \lambda^n m^2\le rI,\qquad I\le\lambda^n m^2 .
$$

Equality in the rank estimate is equivalent, for $r>0$, to $C^2=(m/r)C$. The original lower bound with target dimension $d$ and its scalar-matrix equality condition are also proved. For $m>0$ the upper endpoint is attained exactly at rank one. The window estimate uses a scaled Gaussian integral and Cauchy–Schwarz.

## Chapter 20: main conclusion of Lemma 20.3 from the original hypotheses

`Chapter20NearlyFlatLift.lemma_20_3_main` fixes `n >= 1` and
`0 < a < b`, then chooses `d0 >= 1` before the target dimension `d`
and the projective map `f`. Write `Q = d^(1/n)`. For every `d >= d0`
and every actual holomorphic contractive map
`f : ℂ^n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))`, assume

$$
\frac{1}{|B_{10\sqrt n\,Q^2}|}
\int_{B_{10\sqrt n\,Q^2}}(1-e_f)\le e^{-bQ}.
$$

The theorem constructs a nonzero holomorphic homogeneous lift `G` of
`f` on `norm z < Q^2` such that

$$
\left|\log\|G(z)\|^2-\pi\|z\|^2\right|\le e^{-aQ}.
$$

The mean is the literal normalized Lebesgue integral of the intrinsic
energy deficit. `ProjectiveMetric` proves that this deficit agrees with
the expression in every actual local holomorphic representative. No
global lift, pointwise deficit, Taylor bound, or correcting potential is
supplied to the final theorem.

**The mean-to-pointwise step is proved with a fixed Taylor order.** The
actual metric bound gives intrinsic projector Lipschitz estimates and
uniform affine charts of radius `1/(16*sqrt(pi))`, with chart vector norm
at most `1/2`. Holomorphic line extensions give uniform actual Taylor
remainder bounds. For real source dimension `m = 2*n`, choose a fixed
order `k` and `beta > 0` so that, at an intermediate rate `c` between
`a` and `b`, both `b - m*beta > c` and `k*beta > c`. Applying the proved
fixed-order polynomial mean estimate on balls of radius
`exp(-beta*Q)` yields pointwise deficit at most `exp(-c*Q)` once `d` is
large enough. Every constant and threshold is chosen before the map;
no estimate of how the polynomial norm-equivalence constant grows with
`k` is needed for this strict-rate conclusion.

**The initial analytic lift is constructed.**
`GlobalProjectiveLift.exists_analytic_lift_on_euclideanClosedPolydisk`
starts from the actual local holomorphic and contractive hypotheses.
A finite radial product of intrinsic orthogonal projectors gives a
smooth nonzero frame near the required closed polydisk. Its actual
antiholomorphic derivative is the frame multiplied by an explicitly
defined closed scalar form. `DolbeaultPolydisk.exists_potential` solves
that form using the literal one-coordinate Cauchy--Green primitives on
nested polydisks. Multiplication by `exp(-u)` gives the holomorphic
frame. The finite-dimensional Cauchy power-series theorem proves the
required analyticity from the original differentiability definition.

The previously completed pointwise gauge below then absorbs its
remaining factor `16*pi*n^2*(2^n-1)*Q^4` between the intermediate rate
`c` and the requested rate `a`. This closes the manuscript's main
nearly-flat-ball conclusion with its original mean hypothesis and a
threshold uniform in the map.

The [original lift-and-mean proof](verification/2026-12-10-lift-and-mean/manifest.json) uses a fixed Taylor order. The degree-dependent argument in `Chapter20ExactLift` obtains the exact exponent with polynomial loss.

## Chapter 20: controlled Gaussian lift from pointwise metric deficit

`Chapter20PointwiseGauge.exists_controlled_lift_of_pointwise_deficit`
completes the following conditional construction. Let `n >= 1`, `R > 0`,
and `epsilon >= 0`. Let `F` be a nonzero analytic vector-valued lift on
an open neighborhood of the closed coordinate polydisk of radius `2*R`
in the actual complex Euclidean source space. Assume its actual
Fubini--Study metric is contractive in every direction and its normalized
energy deficit is at most `epsilon` at every point of that polydisk.
Then the proof constructs a nonzero holomorphic `G` on the Euclidean
ball of radius `R`, representing the same projective point as `F`, with

$$
\left|\log\|G(z)\|^2-\pi\|z\|^2\right|
\le C_nR^2\varepsilon,
\qquad C_n=16\pi n^2(2^n-1).
$$

The construction starts with the actual real derivative of
`v(z) = log(norm(F(z))^2) - pi*norm(z)^2`. Its Wirtinger covector is
`alpha_v(x)(w) = (Dv(x)[w] - i*Dv(x)[i*w])/2`.
The actual Fubini--Study formula and Hermitian trace estimate imply
`norm(H_v(x)(e_j,w)) <= 2*pi*n^2*epsilon*norm(w)` for the actual
mixed Hessian. This is also the coordinate antiholomorphic derivative
of `alpha_v`, as proved by the real second-derivative calculation.

`CauchyInteriorError` proves the fixed-circle error
`norm(P_R f(z)-f(z)) <= 2*R*epsilon` for every `norm(z) < R`.
`CauchyPolydisk` then iterates the actual circle integrals, giving
`norm(P_(2R) alpha_v - alpha_v) <= 4*R*(2^n-1)*eta` on the inner
polydisk. The covectors retain the operator norm of the original
Euclidean source. `CauchyPolydiskAnalytic` proves complex `C^1`
regularity of this actual projection from continuous boundary data.
The radial gauge built from the projected field gives
`8*(2^n-1)*R^2*eta`; inserting `eta = 2*pi*n^2*epsilon` gives the
displayed constant. Neither an approximating holomorphic field nor
closedness of that field is assumed by the final construction.

`Chapter20ExponentialGauge.exists_uniform_dimension_threshold` supplies
the final asymptotic step. Set `Q = d^(1/n)` and `R = Q^2`. For
`C >= 0`, real `s`, and `a < b`, it chooses `d0` using only
`n, C, s, a, b`. For every `d >= d0`, every eligible open domain and
every supplied analytic nonzero lift into `EuclideanSpace ℂ (Fin d)`,
the pointwise deficit bound `C*Q^s*exp(-b*Q)` yields

$$
\left|\log\|G(z)\|^2-\pi\|z\|^2\right|\le e^{-aQ}
\quad(\|z\|<Q^2).
$$

The polynomial factor `C_n*C*Q^(s+4)` is absorbed by the actual
exponential limit. The threshold is independent of the chosen lift.

All **107 public declarations in 15 modules** are selected exactly once
by `AuditChapter20Cauchy.lean`. Their combined import-closure build and
exhaustive axiom audit passed; only `propext`, `Classical.choice`, and
`Quot.sound` occur. See the [evidence package](verification/2026-12-10-cauchy-gauge/manifest.json)
and the [complete result map](docs/CHAPTER20_FORMALIZATION.md).

The lift-and-mean continuation above now supplies both inputs from the
original projective map and its mean-deficit condition, proving the main
conclusion of Lemma 20.3. This earlier pointwise theorem remains useful
independently and provides the final factor `Q^4` in `lemma_20_3_exact`.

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

The later Cauchy-gauge continuation above extends the fixed-circle
estimate to every interior point, proves its finite polydisk iteration,
and constructs the holomorphic covector approximation from the actual
mixed Hessian and pointwise metric deficit. The lift-and-mean continuation
also constructs the initial analytic lift and proves the required
strict-rate mean estimate, completing the main conclusion of 20.3.
The qualitative obstruction and this nearly-flat-ball lemma do not by
themselves establish the capacity transfer in 20.5, or the compactness
and attainment needed for the capacity claims.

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
`O(Vwindow^2)`. Lemma 20.8 provides the lift. The localization proof above
uses the improved estimate from Corollary 20.9a with $M=2$.

The proof uses literal Gaussian integrals with independent real and
imaginary linear terms, absolute Gaussian majorants, Fourier/Fubini,
Parseval derived from integrable Fourier inversion, and the actual
outer-product Cauchy--Schwarz inequality. Thirteen new modules and all
**160 public declarations**, including the complex-structure interface,
passed their combined import-closure build and exhaustive axiom audit.
Only `propext`, `Classical.choice`, and `Quot.sound` occur.

The [complete result map](docs/CHAPTER20_FORMALIZATION.md) tracks the subsequent refinement in Corollary 20.9a.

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
`G G* / sum |Gᵢ|²`. The input estimate, supplied by `Chapter20LocalGap.eventually_field` for the application to 20.5, is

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

The full argument now combines these ingredients with the growing-separation lemma and the exact-rate lift in `Chapter20FourierTransfer`. The theta constructions, advanced moment
bounds, and compact-source dependencies from Chapter 19 are also separate.
The [complete 47-result scope and dependency map](docs/CHAPTER20_FORMALIZATION.md)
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
`AuditChapter20Holomorphic.lean` with 137. The same coverage gate
enforced **513 declarations across 40 Chapter 20 modules** at that
checkpoint. The Cauchy-gauge continuation adds `AuditChapter20Cauchy.lean`
with 107 declarations in 15 modules, reaching **620 declarations across
55 Chapter 20 modules** at that checkpoint. The lift-and-mean continuation
adds `AuditChapter20LiftMean.lean`, selecting all **259 public declarations
in 41 new modules**. That Lean audit and its exact-source checker passed
with only the three standard axioms. At that checkpoint the six Chapter 20 audits selected
**879 declarations across 96 modules**, and the exhaustive coverage gate
passed for that selection. The exact-lift and matrix-mass extension brought this to 918 declarations in 107 modules. The polarization and transfer audits add 86 declarations in 18 modules.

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

The baseline audit sources name 193 distinct declarations, represented by 246 printed records across 17 audit files; the 53 records of `Audit.lean` duplicate specialized audits. The density-face extension added 61 distinct declarations in two audit files, reaching 254 declarations and 307 printed records. The fiber-topology extension added another 79 declarations in two audits, reaching 333 declarations and 386 printed records. The Chapter 20 foundation extension added 216 public declarations in two audits, reaching 549 distinct declarations and 602 printed records across 23 files, with 52 source modules. The Gaussian-correlation continuation added 160 declarations in one audit and 13 modules, reaching 709 distinct declarations and 762 printed records across 24 files, with 65 source modules. The holomorphic-gauge continuation added 137 declarations in one audit and 13 modules, reaching 846 distinct declarations and 899 printed records across 25 files, with 78 source modules. The Cauchy-gauge continuation added 107 declarations in one audit and 15 modules, reaching **953 distinct declarations and 1006 printed records across 26 files**, with **93 source modules**. The lift-and-mean continuation adds 259 declarations in one audit and 41 modules, bringing that selection to **1,212 distinct declarations and 1,265 printed records across 27 audits**, with **134 source modules**. The exact lift and matrix mass add 39 public declarations across 11 new modules and one existing module, for 1,251 distinct declarations and 1,304 printed records across 29 audits. At that stage the repository contained 145 source modules. Polarization and transfer add a further 18 modules, 86 declarations and two audits. The theta constructions add 42 modules, 289 declarations and three audits.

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

Further manuscript obligations include the general orientation and spectral reductions, remaining sharp finite-distance and fixed-`A` spectral bounds, global observation-image quotient topology, bundle and Chern-class constructions, sharp Gram-noise constants, and the qutrit quotient and related preparation claims. In Chapter 20 the next steps include sharp test certificates for 20.1 and the mean-dimension argument in 20.22. In particular this extension does not formalize Theorems 10.1, 13.4, or 15.1 of v4.13. See the [detailed ledger](VERIFICATION.md) for the distinction between these obligations and established results. Historical revision notes in `README_R2.md` are not the current verification ledger.
