# Chapter 20: formalization scope and dependencies

**Twenty-two results have Lean proofs under their stated hypotheses.** The numbering follows version 4.15. The proofs from Theorem 20.19 through Corollary 20.21a follow the integrated edition of version 4.17. The table below covers 43 integer-numbered results and four lettered additions.

| Result | Declaration on the original domain | Scope |
|---|---|---|
| Theorem 20.2 | [`Chapter20Quadratic.theorem_20_2`](../SedenionicHopf/Chapter20Quadratic.lean) and `planar_asymptotic` | All three sharp coefficients with the external radial Fourier inputs. The upper bounds and shell counts are unconditional. |
| Lemma 20.3 | [`Chapter20ExactLift.lemma_20_3_exact`](../SedenionicHopf/Chapter20ExactLift.lean) and `lemma_20_3` | Exact exponential rate with polynomial factor, uniformity and both bounds for a single lift |
| Lemma 20.4 | [`Chapter20Polarization.lemma_20_4`](../SedenionicHopf/Chapter20Polarization.lean) and `polarization_bound` | Uniform separation-dependent estimate for the actual projector overlap |
| Theorem 20.5 | [`Chapter20FourierTransfer.theorem_20_5`](../SedenionicHopf/Chapter20FourierTransfer.lean) | Transfer from a Fourier test to a local mean-deficit bound for every center and to a global capacity bound |
| Proposition 20.6 | [`Chapter20SpecialLattices.proposition_20_6`](../SedenionicHopf/Chapter20SpecialLattices.lean) | General lattice gap for all positive target dimensions and the two lower rates from explicit bases |
| Proposition 20.7 | [`Chapter20Hexagonal.proposition_20_7`](../SedenionicHopf/Chapter20Hexagonal.lean) and `all_degrees` | Actual periodic curves, the parity-dependent expansion and the one-sided capacity bound |
| Lemma 20.8 | [`Chapter20LocalReduction.lemma_20_8`](../SedenionicHopf/Chapter20LocalReduction.lean) and `uniform` | All three local hypotheses, including the noncontractive quadratic and planar cases, with explicit polynomial losses |
| Lemma 20.9 | [`Chapter20GaussianCorrelation.lemma_20_9_complex`](../SedenionicHopf/Chapter20GaussianCorrelation.lean) and `window_deconvolved_norm_sq_integral_le` | Both Gaussian identities, integrability, total mass and window estimate |
| Corollary 20.9a | [`Chapter20MatrixMass.corollary_20_9a_complex`](../SedenionicHopf/Chapter20MatrixMass.lean) | Matrix mass, equality cases, a sharper rank bound and the improved window estimate |
| Lemma 20.10 | [`Chapter20Shell.lemma_20_10`](../SedenionicHopf/Chapter20Shell.lean) and `projective` | Frequency cost at the sign change, for the actual trace density and each input of 20.8 |
| Theorem 20.11 | [`Chapter20Slope.theorem_20_11`](../SedenionicHopf/Chapter20Slope.lean) | Sharp slope coefficient in the local estimate on every open ball and the global lower limit for the quadratic cost |
| Corollary 20.12 | [`Chapter20Concentration.corollary_20_12`](../SedenionicHopf/Chapter20Concentration.lean) and `shrinking_bands` | Quantitative mass and moment bounds, with one sequence of lifts for all admissible shrinking bands |
| Theorem 20.13 | [`Chapter20Mean.theorem_20_13`](../SedenionicHopf/Chapter20Mean.lean) | A first-moment lower bound on every ball of radius $Q^3$ and on the capacity gap, with a common constant for all sufficiently large target dimensions. |
| Theorem 20.14 | [`Chapter20Planar.theorem_20_14`](../SedenionicHopf/Chapter20Planar.lean) | Planar bound of order $d^{3/4}e^{-B(a)d}$ for every disk of radius $d^3$ and the capacity gap. |
| Corollary 20.15 | [`Chapter20Slicing.corollary_20_15`](../SedenionicHopf/Chapter20Slicing.lean) | Slicing bound of order $Q^{7/4-n}e^{-B(a)Q}$ on every translated ball of radius $Q^3$ and on the capacity gap. |
| Lemma 20.16 | [`Chapter20Packet.lemma_20_16`](../SedenionicHopf/Chapter20Packet.lean) | Packet energy, square function and fourth moment on a thin planar annulus, including the averaged estimate. |
| Theorem 20.17 | [Chapter20Damping.theorem_20_17](../SedenionicHopf/Chapter20Damping.lean) | Planar absolute mean and capacity gap. The second logarithmic term assumes the sharp planar Fourier input. |
| Lemma 20.18 | [Chapter20Directional.lemma_20_18](../SedenionicHopf/Chapter20Directional.lean) | Two-term directional test on thin planar annuli, uniform for all $1\le p\le2$. |
| Theorem 20.19 | [Chapter20HopfDamping.theorem_20_19](../SedenionicHopf/Chapter20HopfDamping.lean) | First moment on every ball of radius $Q^3$ and the capacity gap with a common lower bound $c Q^{2-n} e^{-B(a)Q}$ for $n\ge2$. |
| Corollary 20.20 | [Chapter20Moments.corollary_20_20](../SedenionicHopf/Chapter20Moments.lean) | All normalized moments and both inverse dimension laws under the sharp planar Fourier test. |
| Lemma 20.21 | [Chapter20Certificate.lemma_20_21](../SedenionicHopf/Chapter20Certificate.lean) | A normalized radial Schwartz test with a strictly positive excess below $10^{-100}$. |
| Corollary 20.21a | [Chapter20Certificate.corollary_20_21a](../SedenionicHopf/Chapter20Certificate.lean) | Exact integer enclosure for that degree-167 construction and the improved tolerance $6.19\cdot10^{-102}$. |

The other 27 entries have open obligations. In 20.1 the three lower bounds on the liminf are proved. Each limit equality now needs only the corresponding Fourier test.

## Gaussian localization before Lemma 20.10

The conclusions of both unnumbered arguments at R:768–804 and equation `eq:linear33`
are proved. [Chapter20Localization.localization](../SedenionicHopf/Chapter20Localization.lean)
uses $Q=d^{1/n}$. Its real-scale version `uniform` allows any target dimension.
Both use one center and one local lift for all conclusions. The theorem
`linear33` gives a threshold for each requested order $j$ that works
simultaneously for every admissible lift.

### One center for the two estimates

Write $T=Q^2$, $A=20\sqrt n\,T$, $S=\kappa Q^{3/2}$ with $\kappa>0$,
$W(x)=\exp(-\pi\lVert x\rVert^2/S^2)$ and $V=(S^2/2)^n$.
For $n\ge 1$, $Q\ge80n\sqrt n$ and $p\ge1$, suppose $h\ge0$ on $B_{Q^3}$
and $h^p$ is integrable there. Let $E$ be its normalized $L^p$ norm.
[GaussianWindowCenter.choose_center](../SedenionicHopf/GaussianWindowCenter.lean)
gives a center $c$ with $\overline B_A(c)\subset B_{Q^3}$ and

$$
\int_{B_T}W(y)^p h(c+y)^p\,dy
\le \left(1+\frac{80n\sqrt n}{Q}\right)(2/p)^n V E^p,
\qquad
\left(\frac{1}{|B_A|}\int_{B_A} h(c+y)^p\,dy\right)^{1/p}
\le \left(\frac{Q}{20\sqrt n}\right)^{2n}E.
$$

[Chapter20WindowLift.uniform](../SedenionicHopf/Chapter20WindowLift.lean)
applies 20.8 at this center for sufficiently large $Q$. It uses $p=2$ for the Hilbert–Schmidt
error and any $p\ge1$ for the absolute trace deficit under contractivity
or in complex dimension one. Holomorphy is local on the original open ball.
For $B>0$, $k\in\mathbb N$ and $E\le A_0 Q^k e^{-BQ}$, the polynomial exponent entering the local
reduction is $k+2n$.

### Entire approximation and linearization

[BargmannEntire.entire](../SedenionicHopf/BargmannEntire.lean) proves complex
differentiability on the whole space from coordinate integrability on $B_T$.
The extension uses the literal integral of 20.9. For a holomorphic input
with $\lVert G(w)\rVert e^{-\pi\lVert w\rVert^2/2}\le M$,
[BargmannApproximation.approximation](../SedenionicHopf/BargmannApproximation.lean) gives

$$
\lVert F(z)-G(z)\rVert e^{-\pi\lVert z\rVert^2/2}
\le 2\cdot4^n M e^{-\pi T^2/16}\quad (\lVert z\rVert<T/2).
$$

For nonvanishing holomorphic $G$ on $B_T$ with $|v|\le\varepsilon\le1$, the [input estimates](../SedenionicHopf/BargmannInput.lean)
supply $M=2$, coordinate integrability and, for $S\ge1$, the mass estimate from 20.9a.
The [cutoff](../SedenionicHopf/GaussianCutoff.lean) is a dilation of one fixed smooth bump.
It equals one on $B_{T/4}$ and vanishes outside $B_{T/3}$. Its product with $v$ is
smooth and compactly supported. Put $L=2^{n+1}$ and

$$
H=(L+2)4^{n+1}e^{-\pi T^2/16}+\varepsilon^2+
(L^2+2)e^{-\pi T^2/(32 S^2)}.
$$

For $e=b-W-W\theta v$, [BargmannLinearization.linearize](../SedenionicHopf/BargmannLinearization.lean)
proves that $e$ and $e^2$ are integrable, with

$$
\lVert e\rVert_1\le H(2S^2)^n,\qquad
\lVert e\rVert_2\le H S^n .
$$

[WindowDecay.negligible](../SedenionicHopf/WindowDecay.lean) reserves half the Gaussian
exponent for integration. When $\varepsilon=CQ^p e^{-BQ}$ with $p$ a fixed natural number,
$\kappa>0$ and $0<B<\pi/(32\kappa^2)$, both norms are at most $Q^{-j} e^{-BQ}$
for every fixed $j$ and all sufficiently large $Q$. The manuscript assumption
$2B+1<\pi/(16\kappa^2)$ implies this rate condition. The weaker condition suffices
for localization and for the low-frequency mass estimate below.

### Fourier estimates used in Lemma 20.10

Let $\lambda=1+S^{-2}$, $R>0$, $R^2=\mu Q+t$, $\mu>0$, $B=\pi\mu/2$ and
$s=\lVert\xi\rVert^2/\lambda^2$.

- [GaussianCorrection](../SedenionicHopf/GaussianCorrection.lean) constructs the
  Schwartz test and proves that its Fourier transform stays nonnegative when
  the original transform is nonnegative. For $u\ge0$ the relative error satisfies
  $0\le 1-e^{-u}\sum_{j=0}^k u^j/j!\le u^{k+1}/(k+1)!$.
  [GaussianCorrectionConvolution](../SedenionicHopf/GaussianCorrectionConvolution.lean)
  proves the uniform convolution error with an explicit Fourier moment.
  [GaussianCorrectionMass.weighted_bargmann_quadratic](../SedenionicHopf/GaussianCorrectionMass.lean)
  bounds its absolute integral against $|D|^2/V$ by $C/Q^2$ for $Q,S\ge1$,
  $t\ge0$ and $k\ge3n+1$. The full shell proof below uses $k=3n+1$.
- [GaussianWindowFourier](../SedenionicHopf/GaussianWindowFourier.lean) gives mass one
  and second moment $n/(2\pi S^2)$ for $|\widehat W|^2/V$.
  [GaussianWindowFourierTilt](../SedenionicHopf/GaussianWindowFourierTilt.lean)
  computes the integral of $e^{\pi\lVert\xi\rVert^2/\lambda}$ against that
  probability density as $(1+1/(2S^2+1))^n$.
- [GaussianDensityDifference.bound](../SedenionicHopf/GaussianDensityDifference.lean)
  proves $\lVert\widehat b-\widehat W\rVert_2\le(H+\varepsilon)S^n$.
  [Chapter20LowFrequency.low_mass](../SedenionicHopf/Chapter20LowFrequency.lean)
  combines this with the tilted integral. For fixed $t$ and the rate and input
  bounds above, uniformly in the target dimension and lift, for large $Q$,

$$
V^{-1}\int_{s\le R^2/2} e^{\pi\lambda s}|\widehat b(\xi)|^2\,d\xi
\le 1+\frac{2^n+1}{\kappa^2Q^3}.
$$

## Frequency cost at the sign change, Lemma 20.10

[Chapter20Shell.lemma_20_10](../SedenionicHopf/Chapter20Shell.lean)
proves `eq:shell33` at R:950–995. Let $a$ be a real Schwartz test on
$\mathbb C^n$ with nonnegative Fourier transform, $\widehat a(0)>0$
and $a(x)\le0$ for $\lVert x\rVert\ge1$. Write $a(x)=r(\lVert x\rVert)$
for the radial case. The theorem uses the literal quantities

$$
\mu=(a(0)/\widehat a(0))^{1/n},\qquad B=\pi\mu/2,\qquad
Q=d^{1/n},\qquad R^2=\mu Q+t,\qquad t>0 .
$$

Suppose $\kappa>0$ and $B<\pi/(32\kappa^2)$. There is $L\ge0$ such that
for every $C\ge0$ and natural $p$, all sufficiently large $d$ and every
holomorphic nonvanishing $G$ on $B_{Q^2}$ with $|v|\le C Q^p e^{-BQ}$,

$$
\frac{n r(0)t-L/Q}{R^2}
\le V^{-1}\int_{R^2/2\le s\le R^2}
\max\{r(\sqrt s/R),0\}\,e^{\pi\lambda s}|\widehat b(\xi)|^2\,d\xi .
$$

Here $R>0$. The [radial identity](../SedenionicHopf/ShellRadial.lean)
uses the norm of the orthogonal quarter-turn $J$. The theorem
`Chapter20Shell.projective` starts directly from the three alternatives
in 20.8 with the manuscript condition $2B+1<\pi/(16\kappa^2)$.
It gives the metric estimate and a lift of the original projective
map satisfying the shell inequality. The dimension threshold may depend
on the prescribed polynomial error. The constant $L$ is chosen first.

### Scalar part of the matrix test

[ShellMatrixScalar.scalar](../SedenionicHopf/ShellMatrixScalar.lean)
subtracts $bI_d/d$ from the unnormalized matrix $p$. In particular the
argument still applies at a zero of $b$. Fourier positivity gives a
nonnegative contribution from each entry of this centered matrix.
[ShellMatrixTest.test](../SedenionicHopf/ShellMatrixTest.lean)
passes to midpoint and displacement, applies the correlation identity
of 20.9, and interchanges the integrals with a proof of absolute integrability.
[ShellTestedMass.transfer](../SedenionicHopf/ShellTestedMass.lean)
uses the corrected test $\varphi$ of order $k=3n+1$ and yields

$$
\frac1{dV}\int \widehat\varphi\,|\widehat b|^2
\le \frac{\lambda^{-n}}V
\int a(-J\xi/(\lambda R)) |D(\xi)|^2\,d\xi+\frac{L_1}{Q^2}.
$$

For the required lower estimate the Taylor multiplier is at least one.
[ShellScalarMultiplier](../SedenionicHopf/ShellScalarMultiplier.lean)
bounds the original transform from below using $1-\cos u\le u^2/2$.
The estimate uses the absolute second moment of $a$.
[ShellScalarWindow.bound](../SedenionicHopf/ShellScalarWindow.lean)
compares $\widehat b$ to $\widehat W$ and, for any $\eta>0$, gives

$$
V^{-1}\int \widehat\varphi\,|\widehat b|^2
\ge R^{2n}\left[\widehat a(0)-K\left(\eta+\frac{R^2}{S^2}
+\frac{(H+\varepsilon)^2}{\eta}\right)\right].
$$

Here $H$ is the linearization bound above. Taking $\eta=Q^{-2}$ makes the
loss in brackets at most $K(5+(\mu+t)/\kappa^2)/Q^2$ for large $Q$.
[ShellSplit.upper](../SedenionicHopf/ShellSplit.lean) uses the
low-frequency bound, takes the positive part on the shell and discards
the nonpositive high-frequency contribution. Bernoulli's inequality
then gives the first-order gain from $(1+t/(\mu Q))^n$.

[ShellCost.uniform](../SedenionicHopf/ShellCost.lean) proves the stronger
intermediate lower bound $n a(0)t/(\mu Q)-L_2/Q^2$ with $a_+(-J\xi/(\lambda R))$
as shell weight. This form does not require radial symmetry. The radial
statement applies to an admissible radial test directly and requires no
construction of a rotational average.

## Theorem 20.11 and the quadratic error

Suppose $r(1)=0$ and $r'(1)<0$. Set $t=1/\pi$.
[SlopeTaylor](../SedenionicHopf/SlopeTaylor.lean) derives the required
regularity of the profile by restriction to a ray and bounds the Taylor
remainder of its positive part on the entire shell.
[SlopeMultiplier.upper](../SedenionicHopf/SlopeMultiplier.lean) uses
$u e^{1-\pi u}\le1/\pi$ with equality at $u=1/\pi$ to bound the weighted
multiplier from above. Combining this with Lemma 20.10 gives
[Chapter20SlopeEnergy.energy_lower](../SedenionicHopf/Chapter20SlopeEnergy.lean).
For $\mathcal A=\{\xi:R^2/3\le s\le 2R^2\}$ and sufficiently large $d$,

$$
\frac1V\int_{\mathcal A}\lVert\xi\rVert^4 |\widehat b(\xi)|^2\,d\xi
\ge \left(\frac{2n r(0)}{-r'(1)}-\frac{D_0}{Q}\right)
R^4 e^{-2BQ}.
$$

[Chapter20CenteredEnergy.centered](../SedenionicHopf/Chapter20CenteredEnergy.lean)
applies this inequality to a holomorphic projective map on $B_{Q^3}$
whose squared Hilbert–Schmidt error is integrable there and whose normalized
quadratic error obeys $E\le A Q e^{-BQ}$.
For each prescribed order $j$, one center and lift realize the weighted
metric upper bound, linearization to order $j$ and the spectral lower
bound above.

### Weighted derivative estimate at R:1000–1034

Write $U=W\theta$ and $v$ for the lift potential. For $Q\ge1$,
[WindowDerivatives.uniform](../SedenionicHopf/WindowDerivatives.lean)
bounds every derivative of order $i\le k$ along real directions of norm
at most one by $C_k Q^{-i} W$. Indeed, in $U(x+Qy)/W(x)$ the variables
$x/Q^2$ and $1/Q$ stay in a fixed compact set on the support at $y=0$.
The rescaled profile has bounded derivatives there.

[WindowSymbol.bound](../SedenionicHopf/WindowSymbol.lean) uses integration
by parts on compactly supported products. For each mixed Hessian entry
the main symbol has magnitude $\pi^2|\xi_j||\xi_k|$ before division by
$\pi$. Contracting against $|\xi_j||\xi_k|$ and applying Cauchy–Schwarz
retains coefficient one. [WindowPhysical.bound](../SedenionicHopf/WindowPhysical.lean)
uses Parseval and the lift identity for the actual discrepancy form.
Only the derivative terms pay the dimension factor from the coordinate
sums in [WindowStep.step](../SedenionicHopf/WindowStep.lean).

On the expanded annulus, the first commutation gains $Q^{-1/2}$ from
the inverse multiplier and $Q^{-1}$ from the window. The finite
[iteration](../SedenionicHopf/WindowCommutator.lean) keeps the first
gain in full and needs just $Q^{-1}$ per subsequent step. For input
$|v|\le C Q^p e^{-BQ}$ and a prescribed $j$, the proof takes
$m=p+2+j$ inner steps and controls derivatives through order $2(m+1)$.
[WindowTail.negligible](../SedenionicHopf/WindowTail.lean) controls
the Gaussian and linearization remainder on the same annulus.
For fixed $t\ge0$, $R^2=\mu Q+t$ with $\mu>0$, and
$0<B<\pi/(32\kappa^2)$, the result is

$$
\pi\left(\int_{\mathcal A}\lVert\xi\rVert^4 |\widehat b(\xi)|^2\,d\xi\right)^{1/2}
\le \left(1+\frac{L}{Q\sqrt Q}\right)
\left(\int_{B_T}W^2\lVert M_f-I\rVert_{\rm HS}^2\right)^{1/2}
+K\sqrt V Q^{-j}e^{-BQ}.
$$

[Chapter20WindowDerivative.uniform](../SedenionicHopf/Chapter20WindowDerivative.lean)
proves this for every fixed $j$. Its specialization `windowder33` takes
$j=1$. The energy used in Lean is the integral on the left divided by $V$
before taking the square root.

### Local and global conclusions

[Chapter20LocalSlope.local_lower](../SedenionicHopf/Chapter20LocalSlope.lean)
chooses $\kappa=\sqrt{\pi/(64B)}$ and compares the two inequalities at
the same center. With $L_*=\pi\mu\sqrt{2n r(0)/(-r'(1))}$ it gives
$E\ge(L_*-F/Q)Qe^{-BQ}$ with a single $F$ for all sufficiently large
dimensions and all maps. [QuadraticBall.lower](../SedenionicHopf/QuadraticBall.lean)
transfers this to every center, including infinite quadratic integrals
at the boundary of an open ball.

[QuadraticAverage.finite_radius](../SedenionicHopf/QuadraticAverage.lean)
transfers a uniform bound $\delta$ at radius $r$ to
$\delta(1-r/T)^n$ at every larger radius $T$. The loss vanishes uniformly
in the center. The proof takes the infimum over centers, then the lower
limit in $T$, then the infimum over entire holomorphic maps. Extended
nonnegative reals permit infinite individual lower limits. A constant
map proves finiteness of the optimal cost for $d>0$.
[Chapter20Slope.theorem_20_11](../SedenionicHopf/Chapter20Slope.lean)
combines the local statement with
$\liminf_{d\to\infty}\mathcal E_{n,d}/(Qe^{-BQ})\ge L_*$.
The [verification record](../verification/2026-12-10-slope/manifest.json)
covers both conclusions.

## Theorem 20.2 and the shortest shell

Let $b$ be a basis of a lattice of covolume one in real dimension $2n$,
with squared minimum $\mu>0$ and $K$ vectors of squared length $\mu$.
Use the radial Fourier test in unit-radius normalization, with
$a(0)=\mu^n\widehat a(0)$.

[The lattice comparison](../SedenionicHopf/LatticeKissing.lean) starts
from a finite set of integer coordinates. Fourier positivity makes the
sum over pairwise differences largest at zero shift. Integrating over
a fundamental domain and exhausting the integer lattice by boxes gives
$\widehat a(0)\le\sum_{i\in F}a(bi)$ whenever the omitted samples
are nonpositive. The [box argument](../SedenionicHopf/KissingBoxes.lean)
uses the limiting proportion of overlap with each fixed translate.
For dilations close to one, all longer vectors can be omitted. The
remaining finite comparison has equality at one. Differentiating it
gives [equation `kissing33`](../SedenionicHopf/KissingSlope.lean)

$$
a(1)=0,\qquad K a'(1)=-2n a(0),\qquad a'(1)<0.
$$

[Chapter20QuadraticLower.lattice](../SedenionicHopf/Chapter20QuadraticLower.lean)
now bounds both the global cost and the local error on every ball of
radius $Q^3$ from below by $(\pi\mu\sqrt K-F/Q)Qe^{-\pi\mu Q/2}$.
The threshold and $F$ are independent of the map and center.
The theorem `perfect_powers` specializes the global estimate to $d=q^n$.

| Complex dimension | Squared minimum | Shortest shell | Fourier hypothesis |
|---|---|---|---|
| 1 | $2/\sqrt3$ | [6 vectors](../SedenionicHopf/TriangularShell.lean) | Unit-radius sharp planar test |
| 4 | $2$ | [240 vectors](../SedenionicHopf/E8Shell.lean) | Sharp test at radius $\sqrt2$ |
| 12 | $4$ | [196560 vectors](../SedenionicHopf/LeechShell.lean) | Sharp test at radius $2$ |

The two natural-radius tests have equal values at the origin in the
physical and Fourier domains. The theorem `rescale` converts them to
unit radius. The proposition [`RadialTest`](../SedenionicHopf/Chapter20Quadratic.lean)
includes the radial profile used to extract the slope. Its implication
`toTest` supplies the hypotheses of `Chapter20SharpRates`. The existence
of the three sharp tests remains an external input.

### Counting the shortest Leech vectors

[Integer coordinates](../SedenionicHopf/LeechCoordinates.lean) give a
bijection between the shortest shell of the chosen basis and integer
vectors of squared length 32 satisfying the parity, code and sum
conditions. The coordinates have units $1/\sqrt8$. The systematic
[Golay code](../SedenionicHopf/LeechWords.lean) has 4096 words.
Its minimum weight, divisibility by four, complement symmetry and
second moment give [759 words of weight eight](../SedenionicHopf/LeechOctads.lean).

| Absolute values of the integer coordinates | Count | Reason |
|---|---:|---|
| Two fours and 22 zeros | 1104 | Choose a pair and two independent signs |
| Eight twos and 16 zeros | 97152 | Each octad allows 128 choices of signs |
| One three and 23 ones | 98304 | Choose the exceptional index and one codeword |

The [even](../SedenionicHopf/LeechEven.lean) and
[odd](../SedenionicHopf/LeechOdd.lean) cases are disjoint.
[`LeechShell.card_shell`](../SedenionicHopf/LeechShell.lean) proves
that their sum is 196560. The same module substitutes this value in
both `lower` for 20.2 and `concentration` for 20.12.

### Upper estimate and matching coefficient

Set $B=\pi\mu/2$. The theta system at $z/\sqrt q$ gives an entire map
with $q^n$ homogeneous coordinates. The [gap to the next shell](../SedenionicHopf/QuadraticRemainder.lean)
and Gaussian moment estimates control the [logarithmic Hessian](../SedenionicHopf/QuadraticTail.lean).
After rescaling, the [directional error](../SedenionicHopf/QuadraticDirectional.lean)
is a sum of cosines with a remainder bounded by $C e^{-Bq}$ on all unit
directions. [Polarization](../SedenionicHopf/QuadraticMatrix.lean) gives
a bound $4nC e^{-Bq}$ in Hilbert–Schmidt norm. Each shortest vector
contributes a rank-one coefficient of norm $\pi\mu q e^{-Bq}$.

The global cost takes an infimum over ball centers before taking
the lower limit over radii. For each radius and each cross term, a
translation through half a period negates its integral. Pairing two
translates preserves the other half-period relations.
[Finite induction](../SedenionicHopf/QuadraticModes.lean) therefore gives
a center where the total cross term is nonpositive. This yields the
square root of the sum of the $K$ squared coefficient norms as an upper
bound. [Young's inequality](../SedenionicHopf/QuadraticModeCost.lean)
keeps the additive error of order $e^{-Bq}$.

The unconditional [upper estimate](../SedenionicHopf/QuadraticUpper.lean)
and the lower bound with the sharp radial test give equation `const33`

$$
\left|\frac{\mathcal E_{n,q^n}}{q e^{-Bq}}-\pi\mu\sqrt K\right|\le C'/q .
$$

[Isometric inclusion](../SedenionicHopf/QuadraticPadding.lean) preserves
the discrepancy and transfers the upper bound to arbitrary large $d$
with $q=\lfloor Q\rfloor$, where $Q=d^{1/n}$. In the plane $q=d$,
$B=\pi/\sqrt3$ and $\pi\mu\sqrt K=2\sqrt2\,\pi$.

## Corollary 20.12 and shrinking bands

[Chapter20Concentration.corollary_20_12](../SedenionicHopf/Chapter20Concentration.lean)
uses the same sharp Fourier hypotheses. Given the quadratic error bound
$(1+\delta)E_*$ on any ball of radius $Q^3$, with $0\le\delta\le1$ and
$E_*=\pi\mu\sqrt K Qe^{-\pi\mu Q/2}$, it produces a window center and
a holomorphic lift of the translated map. The theorem
`corollary_20_12_at_scale` allows any fixed admissible $\kappa$.
The [three instances](../SedenionicHopf/Chapter20ConcentrationExamples.lean)
use the shells in the table. The version `radial` replaces $K$ by
$2na(0)/(-a'(1))$ for any admissible radial test with a simple zero.

For $R^2=\mu Q+1/\pi$, the [density](../SedenionicHopf/ConcentrationDensity.lean)
on the expanded annulus is $\pi^2\lVert\xi\rVert^4|\widehat b(\xi)|^2/(VE_*^2)$.
The upper bound on the mass follows from the centered window estimate.
The [multiplier proof](../SedenionicHopf/ConcentrationMultiplier.lean)
uses $(1+x)e^{-x}\le 1-\min(1,x^2)/9$ for $x\ge-1$, then transfers
the loss from $s$ to $\lVert\xi\rVert^2=\lambda^2s$.
Retaining that loss in Lemma 20.10 yields equation `rigid39`

$$
|\nu(\mathcal A)-1|+
\int_{\mathcal A}\min\{1,(\lVert\xi\rVert^2-\mu Q)^2\}\,d\nu
\le J(\delta+Q^{-1}).
$$

For every $0<\eta\le1$ the mass of the open band
$|\lVert\xi\rVert^2-\mu Q|<\eta$ differs from one by at most
$J(\delta+Q^{-1})/\eta^2$. The theorem `shrinking_bands` chooses one
sequence of lifts for a family of maps indexed by positive target
dimensions. The band mass tends to one for every sequence of widths
with $\eta^2/(\delta+Q^{-1})\to\infty$.

## Theorem 20.13. Refined transfer for the first moment

[Chapter20Mean.theorem_20_13](../SedenionicHopf/Chapter20Mean.lean)
takes a real-valued Schwartz test $a$ with real nonnegative Fourier
transform, $\widehat a(0)>0$ and $a(x)\le0$ for $\lVert x\rVert\ge1$.
For $n\ge1$ it provides $c_{a,n}>0$ such that, for every sufficiently
large $d$ and $Q=d^{1/n}$,

$$
c_{a,n} Q^{3/2-n}e^{-B(a)Q}
\le \min\left\{1-\rho_{n,d},
\frac{1}{|B(z,Q^3)|}\int_{B(z,Q^3)}(1-e_f)\right\}.
$$

The threshold and the constant are independent of $z$ and $f$. The map
$f$ must be holomorphic and contractive on the open ball $B(z,Q^3)$.
The capacity in the statement uses the supremum over centers before
the upper limit in the averaging radius.

### Window and shell estimates

Let $T=Q^2$, $S=\kappa Q^{3/2}$, $V=(S^2/2)^n$ and $B<\pi/(32\kappa^2)$.
The [fixed multiplier](../SedenionicHopf/MeanCutoff.lean) $m$ is smooth,
radial and nonnegative. It equals one for $0.65\le |x|\le 1.1$ and its
closed support lies inside $0.6<|x|<1.3$.
For the Bargmann trace $b$ and the Gaussian $W$ define

$$
\widehat\Phi(\xi)=R^2m(\xi/R)\bigl(\widehat b(\xi)-\widehat W(\xi)\bigr).
$$

[Chapter20MeanWindow.smoothL133](../SedenionicHopf/Chapter20MeanWindow.lean)
produces an integrable $\Phi$ with this pointwise Fourier transform.
For $R^2=\mu Q+1$ and a controlled lift of a contractive map it gives

$$
\int |\Phi| \le A \int_{B_T} W(1-e_f) + D Q^{-j}e^{-BQ}.
$$

The constants $A,D$ are chosen before $j$. Only the threshold depends
on the order of saving. The theorem `uniform` allows $1\le R^2\le H Q$
for any fixed $H$ and uses $|1-e_f|$ without contractivity when the
controlled lift and weighted integrability are available.

The proof keeps an [integrable witness](../SedenionicHopf/MeanNorm.lean)
for each prescribed Fourier transform. [Convolution and dilation](../SedenionicHopf/MeanKernel.lean)
give uniform bounds for the inverse kernels of the rescaled symbols.
The [trace identity](../SedenionicHopf/MeanSymbol.lean) retains the
complex coefficients of every derivative. The [localized recursion](../SedenionicHopf/MeanFrequency.lean)
therefore uses a fixed family of smooth multipliers at every step.
Each step differentiates the window at least once, gaining $Q^{-1}$.
The [iteration](../SedenionicHopf/MeanIteration.lean) uses the same
finite descent as the proof of 20.11. The [terminal bound](../SedenionicHopf/MeanRemainder.lean)
absorbs the volume growth and the polynomial error of the lift.
One extra power in `linear33` covers the factor $R^2$ on the remainder.

For an admissible Fourier test $a$ let $B=B(a)$ and $\mu=2B/\pi$.
[MeanShell.dimension](../SedenionicHopf/MeanShell.lean) proves

$$
\int_{R^2/2\le s\le R^2}(R^2-s)\,|D(\xi)|^2\,d\xi \ge cV,
\qquad s=|\xi|^2/(1+S^{-2})^2.
$$

Here $D(\xi)$ is the deconvolved trace. Projecting each nonzero point
of the unit ball onto its ray's intersection with the unit sphere
bounds the positive part of the test by a constant times $1-|x|^2$.
This applies to nonradial tests as well.

[Chapter20FirstMoment.centered](../SedenionicHopf/Chapter20FirstMoment.lean)
combines the two estimates for the same center and lift of the
original map on $B_{Q^3}$. The hypothesis is that its mean deficit is
at most $Q^{3/2-n}e^{-BQ}$.

### Overlap on patches

[Chapter20Patch.patch33](../SedenionicHopf/Chapter20Patch.lean) gives both
bounds for $E_i=B(z_i,C_0R)$ at $R^2=\mu Q+1$. Write $F$ for the Bargmann
extension, $\lambda=1+S^{-2}$, $u(x)=e^{-\pi\lambda |x|^2/2}F(x)$ and
$p(x)=u(x)u(x)^*$. Then

$$
\int_{E_1\times E_2}\mathrm{Tr}(p(x)p(y))\,dx\,dy\le K R^{2n},
\qquad
\left\|\int_{E_1}p(x)\,dx\right\|_{\mathrm{op}}\le K.
$$

For fixed $B,\kappa,H>0$ and fixed $C,p,C_0$, the theorem `uniform`
works for every $R>0$ with $R^2\le HQ$ and every lift satisfying
`Good` with error $CQ^p e^{-BQ}$. The constant and threshold are
independent of the centers, $R$ and the target dimension. This step
requires no smallness condition on $\kappa$ relative to $B$.
The theorem `dimension` specializes the bounds to the exact lift error
and Fourier scales in `Chapter20FirstMoment.centered`.

The proof uses Lemma 20.4 directly. For

$$
\alpha=\min\{\sqrt{B/(4\pi)},1/4,1/(4\kappa)\},
$$

[PatchDecay.gram](../SedenionicHopf/PatchDecay.lean) gives
$|\langle u(x),u(y)\rangle|\le L e^{-\pi |x-y|^2/2}$
whenever $|x-y|\le\alpha\sqrt Q$. Inside $B(0,T/4)$,
[polarization](../SedenionicHopf/PatchPolarization.lean) and the
[Bargmann approximation](../SedenionicHopf/PatchVectors.lean) control
the two contributions. If either point is outside, its
[window factor](../SedenionicHopf/PatchScale.lean) supplies the full
Gaussian decay. The same estimate for the phased correlation follows
from the overlap identity in Lemma 20.9.

On balls of radius $\alpha R/(2\sqrt H)$, each absolute row integral
is at most $2^n L$. The [Schur estimate](../SedenionicHopf/PatchSchur.lean)
and a [finite covering](../SedenionicHopf/PatchCover.lean) yield the
[Bessel bound](../SedenionicHopf/PatchRows.lean)
$\int_{E_i}|\langle u(x),v\rangle|^2\,dx\le A\lVert v\rVert^2$.
The [operator identity](../SedenionicHopf/PatchMatrix.lean) identifies
the frame with the integral of the Euclidean action of $p$.
Taking $v=u(y)$ and [integrating again](../SedenionicHopf/PatchIntegral.lean)
gives the product estimate with the volume of one ball.

### The first weighted integral in the proof of `dual33`

For every integer $M>2n$,
[Chapter20WeightedCorrelation.weighted](../SedenionicHopf/Chapter20WeightedCorrelation.lean)
gives the estimate

$$
\int_h\int_x |K(x,h)|^2
  \left(1+\frac{\lVert z-x\rVert+\lVert h\rVert}{R}\right)^{-2M}
  \,dx\,dh \le C_M R^{2n}
$$

uniformly in $z$, with $K$ the phased correlation of the same lift.
The change of variables $(x,h)\mapsto (x+h/2,x-h/2)$ has Jacobian
of absolute value one. In the product space with the maximum norm,
a ball is a product of balls. Its overlap mass is bounded by `patch33`
with $C_0=1$. Both endpoints have distance at most
$\lVert z-x\rVert+\lVert h\rVert$ from $z$.

The [averaging lemma](../SedenionicHopf/PatchAverage.lean) applies to any
nonnegative integrable density on a finite-dimensional real normed space
with Haar measure. A bound $A$ on its mass in every radius-$R$ ball gives
a bound $C A$ on its mass against $(1+\lVert x-z\rVert/R)^{-m}$.
The [weight](../SedenionicHopf/PatchWeight.lean) varies by at most $2^m$
within distance $R$, and its integral is a fixed multiple of the volume
of a ball when $m$ exceeds the real dimension. Here $m=2M$ and the
dimension is $4n$.

### The complementary weighted integral and reconstruction

Let $u=R^2-\lVert\xi\rVert^2/\lambda^2$. The smooth nonnegative
[cutoff](../SedenionicHopf/DualCutoff.lean) $\chi$ agrees with
$(1+u^2)e^{-u}$ for $u\ge0$ and vanishes for $u\le-1$. Define

$$
G_h(\xi)=e^{-\pi\lVert\xi-\lambda Jh\rVert^2/(2\lambda)},\qquad
L_h=\mathcal F^{-1}[\chi(u)G_h],\qquad
\Psi=\mathcal F^{-1}[\chi(u)D].
$$

[Chapter20DualKernel.weighted](../SedenionicHopf/Chapter20DualKernel.lean)
proves, for every natural $M$, $R\ge1$ and $1\le\lambda\le2$,

$$
\int_h\int_y |L_h(y)|^2
\left(1+\frac{\lVert y\rVert+\lVert h\rVert}{R}\right)^{2M}\,dy\,dh
\le C_M R^{2n-2}.
$$

The [Plancherel argument](../SedenionicHopf/DualPlancherel.lean)
uses derivatives along a real orthonormal basis. The scaled
[derivatives of the product](../SedenionicHopf/DualSymbol.lean)
through order $M$ have a common squared bound after multiplication by
$(1+\lVert h\rVert/R)^M$. Near each frequency, the change in $u$ on
the scale $1/R$ is a quadratic polynomial with bounded coefficients.
The cutoff derivatives retain a factor $e^{-|u|/2}$.
[Gaussian decay](../SedenionicHopf/DualGaussian.lean) absorbs the
polynomial weight in $h$ on the support of the multiplier. Integrating
the [majorant](../SedenionicHopf/DualEnvelope.lean) in $h$ costs exactly
$4^n$ times $e^{-|u|}$. The [radial estimate](../SedenionicHopf/DualRadial.lean)
uses the scale $R(r-R)$ after dilation by $\lambda$. The radial
Jacobian contributes $R^{2n-1}$ and the width contributes $R^{-1}$.

[Fourier Fubini and Lemma 20.9](../SedenionicHopf/DualReconstruction.lean)
give the exact reconstruction

$$
\Psi(z)=\lambda^n\int_h\int_x K(x,h)L_h(z-x)\,dx\,dh.
$$

Indeed, the second copy of $G_h$ gives
$\int_h G_h(\xi)^2\,dh=\lambda^{-n}$. The correlation is
[jointly continuous and square integrable](../SedenionicHopf/DualCorrelation.lean).
The [weighted product estimate](../SedenionicHopf/DualPair.lean) applies
$2ab\le a^2+b^2$ with reciprocal weights and an extra factor $R$ on
the kernel. Taking $M=2n+1$ gives
$2R\lambda^{-n}|\Psi(z)|\le A R^{2n}+R^2 D_0 R^{2n-2}$.
This proves [equation `dual33`](../SedenionicHopf/Chapter20Dual.lean)
uniformly in $z$ and the target dimension.

### Pairing and transfer to capacity

Write $P=\Re\int\widehat\Phi\,\overline{\chi(u) D}$ and
$t=\pi\lVert\xi\rVert^2/(2\lambda)$. The
[pointwise comparison](../SedenionicHopf/MeanPairPoint.lean) controls
the cross term with the nonnegative square
$|\widehat b-\widehat W|^2$. Thus

$$
2P+R^2\int m(\xi/R)\chi(u)e^t|\widehat W|^2
\ge R^2 e^{-\pi\lambda R^2/2}
\int_{R^2/2\le s\le R^2}(R^2-s)|D|^2.
$$

On the shell the band multiplier equals one for all sufficiently
large $Q$. The [Gaussian error](../SedenionicHopf/MeanGaussianError.lean)
before multiplication by $R^2$ is at most $\delta V e^{-BQ}$ for
every fixed $\delta>0$ and sufficiently large $Q$. A shell lower bound
$c V$ gives the [lower pairing estimate](../SedenionicHopf/MeanPairLower.lean)
$P\ge (c e^{-\pi}/4) V R^2 e^{-BQ}$.

[Fourier Fubini](../SedenionicHopf/MeanPairUpper.lean) bounds the same
quantity by $\lVert\Phi\rVert_1\lVert\Psi\rVert_\infty$.
Choosing the order $j=2n$ in the window estimate absorbs the remainder.
The [scalar comparison and translation](../SedenionicHopf/MeanScalarTransfer.lean)
use $R^2=\mu Q+1$ to convert $R^{3-2n}$ to the order $Q^{3/2-n}$.
The previously proved averaging theorem for projective capacity
transfers the common lower bound on balls to $1-\rho_{n,d}$.

## Theorem 20.14. Planar mean deficit

[Chapter20Planar.theorem_20_14](../SedenionicHopf/Chapter20Planar.lean)
proves that for every real planar Schwartz test $a$ with nonnegative
Fourier transform, $\widehat a(0)>0$ and $a(x)\le0$ for $\lVert x\rVert\ge1$,
there is a single $c_a>0$ such that for all sufficiently large $d$,

$$
1-\rho_{1,d}\ge c_a d^{3/4}e^{-B(a)d},\qquad
B(a)=\frac{\pi a(0)}{2\widehat a(0)} .
$$

The same bound holds for the mean deficit of each admissible map on
every disk of radius $d^3$. The test need not be radial. The declaration
`elementary` uses the explicit Gaussian certificate to obtain $B=2$
unconditionally. The declaration `sharp` obtains $B=\pi/\sqrt3$ given
`Chapter20SharpRates.Test 1 1 (2 / √3)`. Constructing that test remains
part of 20.1.

### Restriction with an exterior error

Put $s=\lVert\xi\rVert^2/\lambda^2$, $A_j=\{j\le R^2-s<j+1\}$,
$A_j^+=\{j-10\le R^2-s\le j+11\}$ and $E_L=\{s>R^2+L\}$. For
$R\ge10$, $1\le\lambda\le2$, $0\le j\le R^2/2$ and $20\le L\le R^2/4$,
[Chapter20Restriction.restrict33](../SedenionicHopf/Chapter20Restriction.lean)
gives the following estimate on any real two-dimensional inner product space.

$$
\int_{A_j^+}|\widehat w|^2\le
640000\,\frac{\sqrt{1+j+L}}{R}\lVert w\rVert_1^2
+32\int_{E_L}|\widehat w|^2.
$$

The declaration `integrable_bound` only requires $w\in L^1$ and
$\widehat w\in L^2$. Both indices may be real. The proof works directly
on the plane and uses a second Hilbert space for the exterior correction.

1. [Factor the signal](../SedenionicHopf/RestrictModulation.lean) into
   $g\overline h$ with $\lVert g\rVert_2^2=\lVert h\rVert_2^2=\lVert w\rVert_1$.
   Each Fourier sample is a matrix coefficient of unitary modulation.
2. Use [four signed coordinate charts](../SedenionicHopf/RestrictCover.lean)
   with vertical coordinate at least $R/3$. A translated grid has horizontal
   spacing $100\sqrt{1+j+L}$ and vertical spacing $200/R$.
   The [chord estimate](../SedenionicHopf/RestrictArc.lean) gives the
   exterior inclusion up to the endpoints of the semicircle. Every
   column contains at most one selected point.
3. In [the regular representation](../SedenionicHopf/RestrictShift.lean)
   of the grid, a balanced pair consisting of a point mass and a scaled
   sequence realizes the negative exterior coefficients. In the orthogonal
   sum the new coefficient vanishes outside the outer circle and agrees
   with the original on the selected arc. The exterior sequence is square
   summable for almost every grid translation.
4. [Nested closed spans](../SedenionicHopf/RestrictSpan.lean) and
   [orthogonal projections](../SedenionicHopf/RestrictProjection.lean)
   give the factor $4$ for finite lists. [Adding the correction](../SedenionicHopf/RestrictList.lean)
   bounds the sum of squared samples by $8\lVert w\rVert_1^2$ plus eight
   times the exterior sum. [Averaging over translations](../SedenionicHopf/RestrictAverage.lean)
   multiplies only the first term by the cell area. Summing the four arcs
   gives the constants above.

### The shell moment and Gaussian averaging

The [common lift](../SedenionicHopf/MeanEnvelope.lean) works whenever the
mean deficit is at most $Q^2 e^{-BQ}$. The existing public statement for
20.13 follows by specializing this threshold. In the plane $Q=d$,
$S=\kappa Q^{3/2}$, $V=S^2/2$, $\lambda=1+S^{-2}$ and $R^2=\mu Q+1$.
The proof keeps the offset $1$ of 20.13. Changing the fixed offset
$1/\pi$ in the manuscript to $1$ changes only a bounded factor in
$e^{\pi\lambda R^2/2}$, which the final constant absorbs. For the witness
$\Phi$, put $e_j=\exp(\pi\lambda(R^2-j))$.

[The pure window moment](../SedenionicHopf/RestrictWindow.lean) is at most
$1/\pi$ when $S,\lambda\ge1$. The [cutoff comparison](../SedenionicHopf/RestrictMoment.lean)
and the [half-open bands](../SedenionicHopf/RestrictPartition.lean) imply
[Chapter20Need.need33](../SedenionicHopf/Chapter20Need.lean). If the initial
shell mass is at least $cV$ for fixed $c>0$, then for sufficiently large $Q$

$$
\frac c4\le
\sum_{j=0}^{\lfloor R^2/2\rfloor}(j+1)\frac{e_j}{VR^4}
\int_{A_j}|\widehat\Phi|^2 .
$$

Set $w_y(x)=\exp(-\pi\lVert x-y\rVert^2/R^2)\Phi(x)$. For integrable
$\Phi$ the [center identity](../SedenionicHopf/RestrictGaussianAverage.lean)
and [physical integral](../SedenionicHopf/RestrictPhysical.lean) give, in
real dimension $2n$,

$$
\int|\widehat w_y(\xi)|^2\,dy =
R^{4n}\int e^{-2\pi R^2\lVert\xi-\eta\rVert^2}|\widehat\Phi(\eta)|^2\,d\eta,
\qquad
\int\lVert w_y\rVert_1\,dy = R^{2n}\lVert\Phi\rVert_1 .
$$

[Joint integrability](../SedenionicHopf/RestrictEnergy.lean) follows when
$\widehat\Phi\in L^2$. In the plane [the Gaussian second moment](../SedenionicHopf/RestrictRetention.lean)
retains at least $(1/2-1/(4\pi))R^2$ of the shifted spectral window mass
in $A_j^+$ for every $\eta\in A_j$. On the actual cutoff support
$\lVert\eta\rVert\le2R$, [the exterior estimate](../SedenionicHopf/RestrictBands.lean)
bounds the integrated tail by
$e^{8\pi}R^2e^{-\pi\lambda(R^2+L)}M$, where
$M=\int e^{\pi\lVert\eta\rVert^2/\lambda}|\widehat\Phi(\eta)|^2\,d\eta$.

### The two estimates on the common lift

[Chapter20RestrictionTransfer.of_cap_and_mass](../SedenionicHopf/Chapter20RestrictionTransfer.lean)
uses the following bounds. Both proofs choose their constants and scale
thresholds before choosing the target dimension, lift and witness.

| Bound | Inequality |
|---|---|
| [`LocalCap`](../SedenionicHopf/Chapter20LocalCap.lean) | $\displaystyle\int_{A_j^+}\lvert\widehat w_y\rvert^2\le K R^6/e_j$ for every center $y$ and every integer $0\le j\le R^2/2$ |
| [`GlobalMass`](../SedenionicHopf/Chapter20GlobalMass.lean) | $M\le H V R^4$ |

For both estimates, [GaussianCapture.bound](../SedenionicHopf/GaussianCapture.lean)
integrates over $\lVert h\rVert<5R$. For $\lVert\xi\rVert\le2R$, this ball
contains the unit ball about $-J\xi/\lambda$. The integral of
$e^{-\pi\lambda\lVert h+J\xi/\lambda\rVert^2}$ therefore exceeds or equals
$e^{-2\pi}$ times the unit ball volume.

**Global estimate.** In the second identity of 20.9 change variables to
$z=x+h/2$ and $w=x-h/2$. At fixed $z$, the second point lies in
$B(z,5R)$. Applying the operator bound of `patch33` on this very ball
gives [an integrated overlap](../SedenionicHopf/GlobalOverlap.lean) at
most $C b(z)$. Integrating in $z$ gives [`patchglobal33`](../SedenionicHopf/Chapter20GlobalPatch.lean)
in every complex dimension $n$,

$$
\int_{\lVert\xi\rVert\le2R}|D(\xi)|^2\,d\xi\le A(S^2/2)^n.
$$

In the plane the [cutoff and Gaussian comparison](../SedenionicHopf/GlobalSpectrum.lean)
then gives $H=2A+4$. In particular the integrated exterior mass is at most
$e^{8\pi}HVR^6 e^{-\pi\lambda(R^2+L)}$ as required by `captail33`.

**Local estimate.** Let $\psi_y(x)=e^{-\pi\lVert x-y\rVert^2/R^2}$ and
write $K_h$ for the correlation at displacement $h$. Completing the
square in the Gaussian convolution gives [a real frequency shift](../SedenionicHopf/CapModulation.lean),

$$
e^{\pi\lVert\xi\rVert^2/\lambda}
|\widehat{\psi_y b}(\xi)|^2 e^{-\pi\lambda\lVert h+J\xi/\lambda\rVert^2}
=e^{\pi\lVert h\rVert^2/(2R^2)}
\left|\widehat{\psi_y K_h}\left(\xi-\frac{Jh}{2R^2}\right)\right|^2.
$$

The right exponential is at most $e^{25\pi/2}$ on the displacement ball.
Parseval and [the physical window bound](../SedenionicHopf/CapPhysical.lean)
give [weighted spectral mass](../SedenionicHopf/CapSpectrum.lean) at most
$C R^{2n}$ on the frequency ball, uniformly in $y$.
On a planar enlarged annulus [the cutoff error](../SedenionicHopf/CapCutoff.lean)
satisfies $|\widehat w_y-R^2\widehat{\psi_y b}|^2\le R^4/e_j$ for large $Q$.
The [band comparison](../SedenionicHopf/CapBand.lean) integrates this error
over a disk of area $O(R^2)$ and controls the trace term with the same
power of $R$. This proves `caplocal33`.

### Transfer to the planar bound

With those inputs, [interpolation](../SedenionicHopf/RestrictInterpolation.lean)
and [normalization](../SedenionicHopf/Chapter20Band.lean) give the single
band bound, with $c_0=1/2-1/(4\pi)$,

$$
\frac{e_j}{VR^4}\int_{A_j}|\widehat\Phi|^2\le
\frac{800\sqrt K}{c_0}\,(1+j+L)^{1/4}\frac{\sqrt{e_j}}{R^{3/2}}\frac{\lVert\Phi\rVert_1}{V}
+\frac{32 e^{8\pi}H}{c_0}e^{-\pi\lambda(j+L)}.
$$

[Summation](../SedenionicHopf/RestrictSum.lean) fixes $L$ before choosing
the dimension threshold. [Comparison with the physical estimate](../SedenionicHopf/RestrictScale.lean)
and averaging give a common lower bound $c_a d^{3/4} e^{-B(a)d}$ on
the mean deficit in every disk of radius $d^3$ and on $1-\rho_{1,d}$.
The two estimates above apply to exactly the same witness from
`MeanEnvelope.centered`, so the only inputs are the Fourier test conditions.

## Corollary 20.15. Slicing in higher dimensions

For fixed $n\ge1$ write $Q=d^{1/n}$. Under the same Fourier test hypotheses
as 20.13, [Chapter20Slicing.corollary_20_15](../SedenionicHopf/Chapter20Slicing.lean)
proves that some $c_{a,n}>0$ works for all sufficiently large $d$, all
centers $z$ and every map with contractive metric on $B(z,Q^3)$,

$$
c_{a,n} Q^{7/4-n} e^{-B(a)Q}\le
\min\{1-\rho_{n,d},\,\operatorname{meanDeficitAt}(f,z,Q^3)\}.
$$

The proof allows nonradial tests. The declaration `elementary` uses the
Gaussian test to obtain $B=(n+1)^{1+1/n}/2$ without an external certificate.
When $n=1$ the power of $Q$ is $3/4$, as in 20.14.

### Restriction on affine planes

Keeping the notation $A_j^+$ and $E_L$ of 20.14, the declaration
[Chapter20SliceRestriction.restriction](../SedenionicHopf/Chapter20SliceRestriction.lean)
gives a constant $F_n$ such that

$$
\int_{A_j^+}|\widehat w|^2\le
F_n R^{2n-3}\sqrt{1+j+L}\,\lVert w\rVert_1^2
+32F_n\int_{E_L}|\widehat w|^2 .
$$

Here $w\in L^1$, $\widehat w\in L^2$, $R\ge20$, $1\le\lambda\le2$,
$0\le j\le R^2/2$ and $20\le L\le R^2/8$. The proof chooses $L$ once
and then takes $R$ large, so this last range suffices.

1. [Choose finitely many complex lines](../SedenionicHopf/SliceFrames.lean)
   by compactness of the unit sphere. For each $\xi$ there is a frame
   $T$ with $\lVert\xi-Tp\rVert\le\lVert\xi\rVert/100$ for some planar point $p$.
   The two real axes of each frame are $x$ and $Jx$.
2. On an affine plane $\theta+Tz$ with $\lVert\theta\rVert<R/4$, recenter
   the coordinates at the closest point to zero. Let $t$ be its squared
   distance divided by $\lambda^2$. Then $0\le t\le R^2/16$. To include
   the last shell, [adjust the planar parameters](../SedenionicHopf/SliceRadius.lean)
   by $u=\max(0,2j-R^2+t)$. Taking $r^2=R^2-t-u$, $i=j-u$ and $b=L+u$
   preserves both sets of integration and $i+b=j+L$. Now $i\le r^2/2$,
   $b\le r^2/4$ and $r\ge R/2$.
3. [Restrict the modulation representation](../SedenionicHopf/SlicePlane.lean)
   to this plane. The affine shift acts unitarily on one vector, so
   the two squared norms still equal $\lVert w\rVert_1$. Apply the
   planar estimate with $r,i,b$.
4. [Average over the offsets](../SedenionicHopf/SliceFubini.lean) in the
   ambient ball $B(0,R/4)$. Fubini gives a weight at each frequency
   equal to the area of $\{z:\lVert\xi-Tz\rVert<R/4\}$. The
   [area bounds](../SedenionicHopf/SliceVolume.lean) are $O(R^2)$ for
   every frequency and at least $cR^2$ on a suitable plane for each
   frequency of the enlarged band. After [summing over the frames](../SedenionicHopf/SliceCover.lean),
   division by $R^2$ cancels the area in the exterior term. The first
   term costs $R^{2n}$ for the offset volume and $R^{-1}$ from planar
   restriction, giving $R^{2n-3}$ after division.

### From the shell sum to the capacity gap

Set $V=(S^2/2)^n$ and keep $R^2=\mu Q+1$ as in 20.13. The
[normalized pure-window moment](../SedenionicHopf/SliceWindow.lean)
is at most $2^n n/(\pi S^2)$, uniformly in $R$. The
[lower bound for the annular sum](../SedenionicHopf/SliceNeed.lean)
therefore holds with the common centered lift in every dimension.

[The local and global estimates](../SedenionicHopf/Chapter20SliceCaps.lean)
bound the localized energy on $A_j^+$ by $K R^{2n+4}/e_j$ and the
weighted input mass by $H V R^4$. Each [retained Gaussian](../SedenionicHopf/SliceRetention.lean)
has mass at least $e^{-2\pi}|B(0,1)| R^{2n}$, by integration over a
ball of radius $1/R$. The [exterior mass](../SedenionicHopf/SliceEnergy.lean)
is at most $e^{8\pi} H V R^{2n+4}e^{-\pi\lambda(R^2+L)}$.

[Interpolation and normalization](../SedenionicHopf/SliceBand.lean)
put the factor $R^{2n}/R^2$ on the normalized first moment. The
[planar summation argument](../SedenionicHopf/SliceSum.lean) now gives

$$
b R^{3/2}e^{-\pi\lambda R^2/2}
\le \frac{R^{2n}}{R^2}\frac{\lVert\Phi\rVert_1}{V}.
$$

Since $R^2=\mu Q+1$, [comparison with the physical bound](../SedenionicHopf/SliceScale.lean)
gives the power $3/4-(n-1)=7/4-n$. Translation and averaging
then give both assertions with the same constant.

## Lemma 20.16. Fourth moment of a thin annulus

[Chapter20Packet.lemma_20_16](../SedenionicHopf/Chapter20Packet.lean)
works in one complex dimension. Fix a positive lower radial ratio $\delta$,
a chord separation constant $c>0$ and a bound $H>0$. The estimate is
uniform for $1\le R$, $R^2\le HQ$ and $1+4M\le \delta R\le r\le 2R$. Here $M$ is the half
width of the fixed frequency square. In particular these size conditions
hold eventually at the scales in the manuscript, with $H$ and $\delta$ chosen
from the comparison constants.

Let $G$ be a nonvanishing holomorphic lift on the ball of radius $Q^2$,
with absolute potential error bounded by $C_0 Q^p e^{-\beta Q}$ for
$\beta>0$. For all sufficiently large $Q$, write $S=\kappa Q^{3/2}$,
$V=S^2/2$, $\lambda=1+S^{-2}$ and let $D$ be the deconvolved transform
of its weighted trace density. A packet is $u_i=\mathcal F^{-1}(m_i D)$.
[The multiplier condition](../SedenionicHopf/Packet.lean) bounds the
operator norms of the real Fréchet derivatives of orders zero through
twelve after the change of variables
$(u,v)\mapsto (r+u/R)\theta_i+vJ\theta_i$. The cap condition on the two inner products
is the support condition in these coordinates. For unit vectors the chord
length equals $2\sin(\alpha/2)$, comparable to angular distance on $[0,\pi]$.
The Lean statement uses $\lVert \theta_i-\theta_j\rVert\ge c/R$ directly.
It follows that the centers $r\theta_i$ are separated by at least $\delta c$.

With $v_i=|u_i|^2$, the conclusions include integrability and

$$
\int\sum_i v_i\le CV,\qquad
\int\Big(\sum_i v_i\Big)^2\le CV\log(2R),\qquad
\int\Big|\sum_i u_i\Big|^4\le CV\log(2R).
$$

The middle estimate also holds for $g_i\ast v_i$ in place of $v_i$ whenever
$g_i$ is measurable and $0\le g_i\le B P_i$, with
$P_i(x)=R^{-1}(1+|x\cdot \theta_i|/R+|x\cdot J\theta_i|)^{-12}$. The constant can depend on
$B$ and the fixed bounds on scales, separation, lift error and multipliers.
It is independent of the target dimension, the finite family and $Q$. Taking every $g_i$ to be zero recovers the three unaveraged bounds.
The proof has four parts.

1. The [finite-scale theorem](../SedenionicHopf/Chapter20Packet.lean)
   assumes the operator estimate on balls of radius $5R$. The uniform
   theorem obtains it from [Chapter20Patch.uniform](../SedenionicHopf/Chapter20Patch.lean).
   For $h_i=-(r/\lambda)J\theta_i$, [endpoint34](../SedenionicHopf/PacketEndpoint.lean)
   sums the trace overlaps of $z$ and $z-h$ over the unit balls around
   $h_i$. Separation gives bounded multiplicity. The resulting endpoint
   functions $a_i$ satisfy $\sum_i a_i(z)\le L e^{-\pi\lVert z\rVert^2/S^2}$.
2. [The inverse kernel estimate](../SedenionicHopf/PacketKernel.lean)
   combines the Jacobian $R^{-1}$ with integration by parts in the
   rescaled coordinates. [Reconstruction](../SedenionicHopf/PacketReconstruction.lean)
   cancels the growing Gaussian factor against the correlation transform.
   Weighted Cauchy–Schwarz and integration in $h$ yield
   [shift34](../SedenionicHopf/PacketShift.lean),
   $v_i(x)\le C(P_i\ast a_i)(x+h_i/2)$. The
   [same-direction convolution](../SedenionicHopf/PacketKernelShift.lean)
   gives the [averaged version](../SedenionicHopf/PacketAverage.lean).
3. Inside a sector of chord diameter one,
   [intersect34](../SedenionicHopf/PacketTubeOverlap.lean) includes the
   relative shift $h_i/2-h_j/2$. At transverse width
   $2^k\le 1+R|\theta_j\cdot J\theta_i|\le 2^{k+1}$ the majorant depends only on $i,k$ and
   has bounded integral. [Summing the widths](../SedenionicHopf/PacketDyadic.lean)
   costs $O(\log(2R))$. [Testing against the endpoint functions](../SedenionicHopf/PacketSquare.lean)
   costs one factor of $V$.
4. The [geometry of a pair sum](../SedenionicHopf/PacketPairGeometry.lean)
   puts either summand in one of two disks of bounded radius. Packing and
   [Plancherel on the square](../SedenionicHopf/PacketFourth.lean) control
   the fourth moment. A [finite partition of the circle](../SedenionicHopf/PacketSector.lean)
   combines the sectors, and [PacketMoments](../SedenionicHopf/PacketMoments.lean)
   keeps one constant for all three moments.

## Lemma 20.18. Directional testing on a thin annulus

[Chapter20Directional.lemma_20_18](../SedenionicHopf/Chapter20Directional.lean)
proves (outertest34) in the plane. Write $L=\log(2R)$ and
$\eta=V^{-1/p}(\int |f|^p)^{1/p}$. For $A>0$ the estimate is

$$
\frac1V\left|\int f\,\overline{\sum_i a_i}\right|
\le K\left(LA(\eta/A)^{p/2}+\left[L(\eta/A)^p\right]^{1/4}\right).
$$

The constant depends only on the fixed separation $c>0$, lower radial
ratio $\delta>0$, cap width $M\ge0$ and energy constant $D>0$. It is
uniform for $1\le p\le2$, $R\ge1$, $\delta R\le r\le 2R$ and $V>0$.

The finite family has unit directions separated by at least $c/R$ in
chord length, as in Lemma 20.16. Each $a_i$ belongs to complex $L^2$,
with essential Fourier support in the [cap](../SedenionicHopf/Packet.lean)
of radial half-width $M/R$ and transverse half-width $M$. The test
$f$ belongs to $L^2$ with integrable $|f|^p$. The assumptions on the
three energies are

$$
\sum_i\|a_i\|_2^2\le DV,\qquad
\left\|\sum_i P_i*|a_i|^2\right\|_2^2\le DVL,\qquad
\sum_i\int_{\xi\cdot\theta_i\ge r-(M+2)/R}|\widehat f(\xi)|^2\,d\xi\le DV.
$$

Here $P_i$ is the positive tube kernel of Lemma 20.16. The statement
includes integrability of the squared sum of tube averages. Squaring
the bound on its norm and taking a common upper bound gives the single
constant $D$ used above.

### How the two terms arise

1. The [unitary Fourier transform](../SedenionicHopf/OuterProjectionFourier.lean)
   extends the transform on Schwartz functions to complex $L^2$.
   The [half-plane projection](../SedenionicHopf/OuterProjection.lean)
   of the real height $H_y$ has real part $H_y/2$ almost everywhere.
   [Gaussian regularization](../SedenionicHopf/OuterProjectionGaussian.lean)
   preserves nonnegative real part. The exponential series and the
   Lipschitz estimate on the right half-plane give [positive frequency
   support of the correction](../SedenionicHopf/OuterProjectionExp.lean)
   after passing to the limit.
2. A [real Schwartz window](../SedenionicHopf/OuterCapWindow.lean)
   has squared integral one and Fourier support in the unit disk.
   For $b=1+|x-y|/R$ the height is $\log\max(1,|f(x)|/(A b^{40}))$.
   [OuterLog.hy34](../SedenionicHopf/OuterLog.lean) bounds the integral
   of $b^k H_y^q$ against $dx\,dy/R^2$ by
   $q!\int(1+|z|)^{-4}\,dz\ V(\eta/A)^p$ for all integers
   $q\ge1$ and $0\le k\le36$.
3. Within each sector the half-plane indicators change value at most
   once. The [dyadic identity](../SedenionicHopf/OuterTree.lean) and
   [Plancherel at each level](../SedenionicHopf/OuterTreePlancherel.lean)
   control the sum with the damped factors. The [first term](../SedenionicHopf/OuterClipped.lean)
   follows by clipping the root and applying Cauchy–Schwarz to the jumps.
   [Padding by zero packets](../SedenionicHopf/OuterTreeTransfer.lean)
   leaves the pairing unchanged and costs no extra tail energy.
4. Transverse modulations commute with the projection, giving
   [contraction along almost every line](../SedenionicHopf/OuterCapProjection.lean).
   [Cap localization](../SedenionicHopf/OuterCapPacket.lean) costs a factor
   $b^{12}$. Cauchy–Schwarz splits it into squared weights $b^{-4}$ and
   $b^{28}$ for the tube sum and the squared height. This gives
   [the correction estimate](../SedenionicHopf/OuterCorrection.lean).
5. [Both window factors](../SedenionicHopf/OuterProduct.lean) lower
   the Fourier threshold by at most $2/R$ in total. The [restricted
   pairing](../SedenionicHopf/OuterPair.lean) and the tail budget give
   the fourth root in the second term. The proof [averages the original
   pairing](../SedenionicHopf/OuterAverage.lean) against scalar bounds,
   so the projected functions can be chosen separately at each center.
   The [sector estimate](../SedenionicHopf/OuterSector.lean) and
   [finite partition](../SedenionicHopf/OuterTreeGlobal.lean) yield the
   stated bound.

### Application to Theorem 20.17

[Chapter20DampedTest.annular](../SedenionicHopf/Chapter20DampedTest.lean)
applies the result with $p=1$. Suppose a measurable band $S$ is covered
by nonnegative multipliers with $\sum_i m_i\ge1$ on $S$ and
$\widehat a_i=m_i\widehat f$ almost everywhere. Under the geometric,
packet and tail hypotheses above, Plancherel and the choice
$A=L^{-1}\eta^{-1/3}$ for $\eta>0$ give

$$
\frac{1}{V}\int_S |\widehat f|^2
\le C \sqrt{L}\left(\frac{\int |f|}{V}\right)^{1/3}.
$$

For $\eta=0$ the proof takes $A=1$. The two terms in the directional
estimate then vanish.

## Theorem 20.17. Planar mean deficit up to logarithmic factors

Let $a$ be a real planar Schwartz function with $\widehat a\ge0$,
$\widehat a(0)>0$ and $a(x)\le0$ for $\|x\|\ge1$.
[Chapter20Damping.theorem_20_17](../SedenionicHopf/Chapter20Damping.lean)
gives a constant $c_a>0$ such that, for all sufficiently large $d$,
every open disk $U$ of radius $d^3$ and every holomorphic
$f:U\to\mathbb{CP}^{d-1}$ satisfy

$$
\frac{1}{|U|}\int_U |1-e_f| \ge
c_a\frac{d}{(\log d)^{3/2}}e^{-B(a)d}.
$$

The [absolute mean](../SedenionicHopf/Chapter20DampAbsolute.lean)
uses the extended nonnegative integral, which permits infinite error
near the boundary. The declaration `absolute` gives the real integral
version for integrable error. Neither statement assumes contractivity.

### From the centered witness to the band estimate

Set $\lambda=1+S^{-2}$, $r_j=\lambda\sqrt{R^2-j}$ and
$f_j=R^{-2}\exp(\pi\lambda(R^2-j)/2)\Phi$. The proof uses the same
integrable witness $\Phi$ on every band $0\le j\le R^2/2$.

1. [DampCover.cover](../SedenionicHopf/DampCover.lean) constructs a
   nonnegative cover from a $1/R$-separated net on the circle.
   The [rescaled symbols](../SedenionicHopf/DampCoverProfile.lean)
   have uniform derivative bounds through order 12 after multiplication
   by $\exp(\pi(r_j^2-\|\xi\|^2)/(2\lambda))$.
2. The [half-plane count](../SedenionicHopf/DampTailCount.lean) at $\xi$
   is bounded by $K(1+\sqrt{\max(0,\|\xi\|^2-r_j^2+4(M+2))})$.
   The Gaussian weight absorbs this factor.
   [DampTail.outertail34](../SedenionicHopf/DampTail.lean) deduces the
   summed directional tail bound from the global weighted mass.
   Each cap lies in its own half-plane, giving the total packet energy bound.
3. [DampWitness.lift](../SedenionicHopf/DampWitness.lean) gives an
   $L^2$ representative using the square-integrable spectrum.
   The [cutoff identity](../SedenionicHopf/DampPlateau.lean) and
   [Plancherel comparison](../SedenionicHopf/DampPackets.lean) split the
   packets into the terms of Lemma 20.16 and Gaussian corrections.
   Each [correction](../SedenionicHopf/DampGaussian.lean) has squared
   $L^2$ norm at most $S^{-2}$. There are $O(R)$ directions and
   $R\le S^2$. The [tube estimate](../SedenionicHopf/DampTubes.lean)
   transfers the square function bound using the mass and supremum of
   the tube kernels.
4. [DampUniform.bands](../SedenionicHopf/DampUniform.lean) combines
   Lemmas 20.16 and 20.18 with these bounds. One threshold and one
   constant work for every band, including the last. With $L=\log(2R)$
   and $\epsilon_j=\|f_j\|_1/V$, the result is

$$
\frac{1}{V}\int_{A_j}|\widehat f_j|^2
\le K\sqrt L\,\epsilon_j^{1/3}.
$$

[Summing the bands](../SedenionicHopf/DampSumScalar.lean) uses convergence
of $\sum_{j\ge0}(j+1)e^{-\pi j/6}$. Cubing the estimate produces the
factor $L^{3/2}$. The [scale comparison](../SedenionicHopf/DampSumScale.lean)
then gives the stated power of $\log d$.

### Capacity gap and the sharp planar input

For contractive maps, [averaging over centers](../SedenionicHopf/Chapter20DampTransfer.lean)
gives the same lower bound for $1-\rho_{1,d}$. The declaration `elementary`
uses the Gaussian certificate with $B(a)=2$ and has no test hypothesis.

The second conclusion `second34` assumes `Chapter20SharpRates.Test 1 1 (2 / √3)`
from 20.1. Its existence remains open. This input gives $B(a)=\pi/\sqrt3$.
Combining the lower bound with the hexagonal upper bound of Proposition 20.7,
[DampSharp.second34](../SedenionicHopf/DampSharp.lean) takes $C=2$ in the
following estimate for all sufficiently large $d$.

$$
\left|-\log(1-\rho_{1,d})-\left(\frac{\pi d}{\sqrt3}-\log d\right)\right|
\le C\log\log d.
$$

## Theorem 20.19. First moment in higher dimension

[Chapter20HopfDamping.theorem_20_19](../SedenionicHopf/Chapter20HopfDamping.lean)
proves both assertions of (20.43), p. 290 of version 4.17. Fix $n\ge 2$
and a real Schwartz function $a$ on the complex source, with
$\widehat a\ge0$, $\widehat a(0)>0$ and $a(x)\le0$ when $\|x\|\ge1$.
The test may be nonradial. Set

$$
Q=d^{1/n},\qquad
B(a)=\frac{\pi}{2}\left(\frac{a(0)}{\widehat a(0)}\right)^{1/n}.
$$

There is $c>0$ such that for all sufficiently large $d$ the deficit
averaged over any ball of radius $Q^3$ is at least $cQ^{2-n}e^{-B(a)Q}$
for every map satisfying `HasContractiveMetricAt` throughout that ball.
The same constant works for $1-\rho_{n,d}$. The second declaration,
`elementary`, supplies an explicit Gaussian test with exponent
$(n+1)^{1+1/n}/2$.

Write $m=2n$ with $n\ge2$ and $M=R^{m-2}$. The two declarations
[geometry and packets](../SedenionicHopf/Chapter20HopfDirections.lean)
cover the choice of directions, the outward Fourier tails and the
first inequality of `hopfpack39`. They also reduce the mass of each
band in `need33` to a physical pairing.

### Counting directions and Hopf circles

[HopfPacking.sphere_count](../SedenionicHopf/HopfPacking.lean)
works on a real inner product space of dimension $m>0$. Suppose that
$R\ge1$, $r\ge R/2$ and the unit directions are $1/R$-separated.
In any closed ball of radius $t\ge0$ the number of centers $r\theta$
is at most

$$
12^m(1+t)^{m-1}.
$$

For each center in the ball take the points $(r+k)\theta$ for integers
$0\le k<\lceil1+t\rceil$. At equal radii their separation is at least
$1/2$. At distinct radii the reverse triangle inequality gives at
least one. The disjoint open balls of radius $1/4$ around these points
fit in the ball of radius $3(1+t)$ about the original center.
Dividing the volume bound by the number of layers gives the estimate.

[HopfNetBase.circles](../SedenionicHopf/HopfNetBase.lean) takes a
maximal family of unit representatives with separation $1/R$ under
every change of phase. [HopfNet.directions](../SedenionicHopf/HopfNet.lean)
uses one maximal chordal net of phases for all of these representatives.
Projection onto the real axis covers $[-1,1]$, so at least $R$ phases
are needed. The resulting directions are $1/R$-separated and cover
the sphere within $2/R$. Applying the sphere count in dimensions
two and $m$ gives the [three cardinality bounds](../SedenionicHopf/HopfDirections.lean).

| Family | Upper bound |
|---|---|
| Phases per circle | $288R$ |
| Distinct Hopf circles | $C_n R^{2n-2}$ |
| Sampled directions | $C_n R^{2n-1}$ |

Here $C_n=12^{2n}2^{2n-1}$. The proof only uses separation and covering
of the phases, so equal spacing is unnecessary.

### Smooth caps and the centered spectrum

For the centered spectrum, let $S=\kappa Q^{3/2}$,
$R=\sqrt{\mu Q+1}$, $\lambda=1+S^{-2}$ and $V=(S^2/2)^n$.
The statement assumes $B,\kappa,\mu>0$ and a lift $G$ satisfying
`BargmannInput.Good` on the ball of radius $Q^2$ with error
$C Q^p e^{-BQ}$. The integrable witness $\Phi$ has Fourier transform
`MeanRemainder.spectrum` for these data. For all sufficiently large $Q$,
choose the directions once for all bands $0\le j\le R^2/2$. With
$r=\lambda\sqrt{R^2-j}$, [HopfCap.cover](../SedenionicHopf/HopfCap.lean)
gives nonnegative multipliers bounded by one whose sum is at least one
on the thin band. Their supports satisfy

$$
|\langle\xi,\theta\rangle-r|\le24/R,\qquad
\|\xi-\langle\xi,\theta\rangle\theta\|\le24.
$$

The [rescaled symbols](../SedenionicHopf/HopfCapProfile.lean) have
uniform derivative bounds through any prescribed finite order $N$,
including $N=4m+20$, both before and after Gaussian reweighting.
[HopfOverlap](../SedenionicHopf/HopfOverlap.lean) bounds the overlap
of the caps and of the unit balls centered at $-(r/\lambda)J\theta$.

At frequency $\xi$ the number of outward half-spaces through the
relevant caps grows at most as a polynomial of degree $m-1$ in the
square root of the positive radial excess. The
[exponential weight](../SedenionicHopf/HopfTailCount.lean)
absorbs this factor. For $f_j=R^{-2}\exp(\pi r^2/(2\lambda))\Phi$, the
[global weighted mass](../SedenionicHopf/Chapter20SliceCaps.lean)
then controls the sum of the Fourier tails,

$$
\sum_\nu\int_{\langle \xi,\theta_\nu\rangle\ge r-26/R}
|\widehat f_j(\xi)|^2\,d\xi \le C' V.
$$

The
[packet construction](../SedenionicHopf/HopfTailCentered.lean)
gives $\widehat a_\nu=m_\nu\widehat f_j$ and

$$
\sum_\nu\|a_\nu\|_2^2\le C' V.
$$

[HopfPairing.part](../SedenionicHopf/HopfPairing.lean) bounds
`SliceNeed.part` by $V^{-1}|\int f_j\,\overline{\sum_\nu a_\nu}|$.
The directions and multipliers are chosen before the centered witness.

### Shifted tubes and the square of the sum

[Chapter20ShiftedTubes.hopfpack39](../SedenionicHopf/Chapter20ShiftedTubes.lean)
uses the same packets for both estimates. For $N=4m+20$ define

$$
w_{R,H,\theta}(x)=1+\frac{|\langle x,\theta\rangle|}{R}
  +\frac{\|\operatorname{proj}_{\theta^\perp}x\|}{H},
\qquad P_\theta=R^{-1}w_{R,1,\theta}^{-N}.
$$

[TubeEndEnergy.endpoint34](../SedenionicHopf/TubeEndEnergy.lean) controls
the sum of endpoint densities by a Gaussian of width $S$. The
[normalized kernel](../SedenionicHopf/TubeKernel.lean) and
[endpoint shift](../SedenionicHopf/TubeEndShift.lean) bound both the
squared main term and its tube average by a convolution with the
endpoint density, translated by $h_\theta/2$, where
$h_\theta=-(r/\lambda)J\theta$.

In a sector of chord diameter one, let
$H\le1+R\|\theta-\varphi\|\le2H$ and
$Y=y+(h_\theta-h_\varphi)/2$. Put
$F(x)=w_{R,1,\theta}(x)w_{R,1,\varphi}(Y-x)$.
[TubeGeometry.widen](../SedenionicHopf/TubeGeometry.lean) gives
$w_{R,H,\theta}(y)\le12F(x)$. Choose $z$ with $F(z)\le 2\inf F$.
The two transverse projections of $x-z$ are bounded by $3F(x)$.
The angle estimate then gives the shorter tube
$w_{R/H,1,\theta}(x-z)\le19F(x)$ in
[TubeCross.short](../SedenionicHopf/TubeCross.lean).
This also works when the directions coincide.

The [rank-one determinant](../SedenionicHopf/TubeScale.lean) gives
the [mass bound](../SedenionicHopf/TubeMass.lean) for every positive
longitudinal radius. Integrating the shorter tube costs $O_n(R/H)$.
[TubeOverlap.intersect34](../SedenionicHopf/TubeOverlap.lean) yields

$$
(P_\theta*P_\varphi)(Y)\le
\frac{C_n}{R H}\,w_{R,H,\theta}(y)^{-m-2}.
$$

The right side is independent of $\varphi$ and has mass $O_n(H^{m-2})$.
[TubeSum.bound](../SedenionicHopf/TubeSum.lean) sums the dyadic groups
and the sectors. Since $m\ge4$, the dyadic sum costs $O_n(R^{m-2})$.
[TubePackets.compare](../SedenionicHopf/TubePackets.lean) bounds the
squared $L^2$ error of the Gaussian subtraction by $S^{-2}$ per cap.
[TubeStability.stable](../SedenionicHopf/TubeStability.lean) uses the
kernel mass and supremum, the cap count and $R\le S$ to absorb the
sum of these errors. Thus [TubeCentered.square](../SedenionicHopf/TubeCentered.lean)
proves integrability and the second estimate for $B_\nu=P_\nu*|a_\nu|^2$,

$$
\int\Big(\sum_\nu B_\nu\Big)^2\le C R^{m-2} V,\qquad V=(S^2/2)^n.
$$

### Damping on a tree of spherical patches, version 4.17, p. 292

The first estimate of `hopfpack39`, the multiplier identity and the
cap multiplicity in `Covered` supply the packet inputs to
[Chapter20SphereTree.level](../SedenionicHopf/Chapter20SphereTree.lean).
Use $m=2n$, a child side $d$ and parent side $h=2d$. For the same set
of occupied children the theorem gives integrability and both bounds

$$
\int F_h^2 \le P D V,\qquad
\int S_{h,y}^2 \le C_n (1/h)^{2n-2}\int |H_y|^2 .
$$

Here $P$ is the cap multiplicity and $D V$ bounds the sum of individual
packet energies. [SphereGroups.grouped](../SedenionicHopf/SphereGroups.lean)
allows arbitrary disjoint groups. It uses Cauchy–Schwarz at each
frequency on the active multipliers before summing the group energies.

[SphereGrid](../SedenionicHopf/SphereGrid.lean) uses half-open
orthonormal-coordinate cubes with origin shifted to $(-2,\ldots,-2)$.
Integer division by two defines the parent. Cell parity gives $2^m$
colors, and different cells of one color separate their points by at
least $d$. [SphereLevel.rep](../SedenionicHopf/SphereLevel.lean)
selects a direction in each occupied cell once, so that it is used
consistently in the two adjacent differences.

At a nonzero frequency $\xi$, [SphereCrossing.band](../SedenionicHopf/SphereCrossing.lean)
puts the child representative within $mh$ of the equator whenever the
two strict half-space indicators disagree. Use separation $r=d/2$
and band parameter $4m$ even on the coarsest edge.
[SpherePacking.band_count](../SedenionicHopf/SpherePacking.lean)
gives an alternative to integrating the shell–slab volume in the paper.
Dilate by $1/r$, stack $\lceil1/r\rceil$ radial layers and translate
each layer along the band normal at fixed spacing. The expanded family
stays separated in a ball of radius $O_m(1/r)$. Dividing the ambient
count by both layer counts gives the exponent $m-2$.
[SphereProjection.norm_edges_eq](../SedenionicHopf/SphereProjection.lean)
integrates this crossing multiplicity against the spectral energy.
The frequency zero contributes nothing.

[SphereTree.damped](../SedenionicHopf/SphereTree.lean) telescopes
the actual exponential multipliers for any fixed real $L^2$ input.
The exceptional null set is independent of the packet coefficients.
[Chapter20SphereTree.sampled](../SedenionicHopf/Chapter20SphereTree.lean)
chooses a common depth $L$ for a `Sample` with $R\ge1$. Writing
$h_j=4/2^j$, it proves $m h_L < 1/R$ and
$\sum_{j<L} h_j^{-(n-1)}\le(2mR)^{n-1}$.

### Integrated pairing, pp. 292–293

[Chapter20SphereDamping.bands](../SedenionicHopf/Chapter20SphereDamping.lean)
retains the witnesses of `hopfpack39`. A single real Schwartz function
$\chi$ has $\int\chi^2=1$ and Fourier support in the unit ball.
Write $\chi_y(x)=\chi((x-y)/R)$, $d\gamma(y)=dy/R^m$,
$w=1+\|x-y\|/R$, $N=4m+20$, $D_0=2N+4m+10$ and
$\epsilon_j=\|f_j\|_1/V$. For any threshold $A>0$ set
$H_y=\log^+(w^{-D_0}|f_j|/A)$ and $w_{\nu,y}=P^+_{\theta_\nu}H_y$.
Here $A$ denotes the inner threshold of `SphereBand.Estimates`, separate
from the uniform derivative bound in `Covered`.

[SphereLog.hy34](../SedenionicHopf/SphereLog.lean) controls the second
and fourth logarithmic moments. The [inner integrals](../SedenionicHopf/SpherePairing.lean)
are continuous in $y$ for both the complex and absolute integrands.
The proof takes a common almost-everywhere convergent subsequence for
the finitely many projected heights. With $D_{\nu,y}=e^{-2w_{\nu,y}}$,
[SphereIntegral.damped](../SedenionicHopf/SphereIntegral.lean) gives

$$
\int\!\int \chi_y^2 |f_j|\left|\sum_\nu a_\nu D_{\nu,y}\right|\,dx\,d\gamma(y)
\le C V\sqrt{M A\epsilon_j}.
$$

It also bounds the norm of the complex iterated integral.
[SphereWeighted.normalized](../SedenionicHopf/SphereWeighted.lean)
uses the second packet estimate and the fourth logarithmic moment to give

$$
\int\!\int w^N\Big(\sum_\nu B_\nu\Big) H_y^2\,dx\,d\gamma(y)
\le C' V\sqrt{M\epsilon_j/A},\qquad B_\nu=P_\nu*|a_\nu|^2.
$$

### Removing the damping and optimizing the threshold

[SphereReproduce.bound](../SedenionicHopf/SphereReproduce.lean)
gives $|a_\nu|^2\le C B_\nu$ almost everywhere by a smooth reproducing
multiplier. [SphereAlong.majorant](../SedenionicHopf/SphereAlong.lean)
evaluates $B_\nu$ where the line through $x$ has the same longitudinal
coordinate as $y$. Up to the fixed decay constant, this gives a bounded
measurable weight $p$ with $\chi_y^2 B_\nu\le p\le L w^N B_\nu$.

[SphereTransverse.split](../SedenionicHopf/SphereTransverse.lean)
pushes the energy measure $|F|^2 dx$ to $\theta^\perp$. The pushforward
is the sum of the corresponding measures of $P^+_\theta F$ and
$F-P^+_\theta F$. This follows from orthogonality, commutation with
transverse modulations and uniqueness of finite measures by their
characters. It gives contraction against $p$ on integrating, without
choosing coordinates or measurable suprema along the lines.

[SphereAnnulus.correction](../SedenionicHopf/SphereAnnulus.lean)
bounds the row integrals of $\sum_\nu\chi_y^2 |a_\nu|^2 |w_{\nu,y}|^2$
by an integrable function of $y$ of total mass at most
$C V\sqrt{M\epsilon_j/A}$. The two factors $\chi_y$ in the pairing cost
$2/R$ in frequency. The [support and restriction lemmas](../SedenionicHopf/SphereRestriction.lean)
therefore use precisely $\xi\cdot\theta_\nu\ge r-26/R$. Their summed
windowed test energy is at most $DV$.

[SpherePair.estimate](../SedenionicHopf/SpherePair.lean) first applies
Cauchy–Schwarz at a fixed center. [SphereRemove.pairing](../SedenionicHopf/SphereRemove.lean)
then averages the original finite sum. With the nonnegative cap cover,
[Chapter20SphereAnnulus.bands](../SedenionicHopf/Chapter20SphereAnnulus.lean)
proves the last bound on p. 293 before the return to the mean deficit,

$$
\operatorname{part}_j \le
C\left(\sqrt{M A\epsilon_j}+(M\epsilon_j/A)^{1/4}\right)
\le C'(M\epsilon_j)^{1/3}.
$$

The second inequality uses the [chosen threshold](../SedenionicHopf/SphereBalance.lean)
$A=(M\epsilon_j)^{-1/3}$ for positive mass and $A=1$ for zero mass.

### Transfer to every ball and the capacity gap

[SphereSum.lower](../SedenionicHopf/SphereSum.lean) inserts this estimate
in `SliceNeed.need33` for the same $\Phi$ at every index. The summable
weights $(j+1)e^{-\pi j/6}$ give

$$
b R^2 e^{-\pi\lambda R^2/2}\le M\|\Phi\|_1/V.
$$

The [centered witness](../SedenionicHopf/MeanEnvelope.lean) supplies
both the required shell mass and the physical estimate
$\|\Phi\|_1\le A_0 V\epsilon+D Q^{-2n}e^{-B(a)Q}$.
[SphereTransfer.lower](../SedenionicHopf/SphereTransfer.lean)
absorbs this error and uses $R^2=\mu Q+1$ to obtain the factor
$Q^{2-n}$. When the initial deficit exceeds $Q^2 e^{-B(a)Q}$ the
claim follows directly. Finally `MeanScalarTransfer.global_transfer`
translates the centered estimate and proves the capacity inequality
for the same constant. The [three local audits](../verification/2026-12-11-hopf-damping/manifest.json)
include both final declarations.

## Corollary 20.20. All planar moments and the inverse dimension law

[Chapter20Moments.corollary_20_20](../SedenionicHopf/Chapter20Moments.lean)
follows p. 294 of version 4.17. Its only external hypothesis is
`Chapter20SharpRates.Test 1 1 (2 / √3)`, the sharp planar Fourier
certificate in 20.1. The argument works for nonradial tests.
The quantitative estimates on tests do not construct this certificate.

### From disks to the optimal error

[MomentNorm](../SedenionicHopf/MomentNorm.lean) equips an open disk
with normalized Lebesgue measure. On the complex line the scalar
Hilbert–Schmidt discrepancy equals $|1-e_f|$. The exponent lives in
the extended nonnegative reals, so $p=\infty$ is an actual parameter.
Continuity and positivity of the measure of every open subdisk turn
the essential supremum into the pointwise supremum.
[MomentCost](../SedenionicHopf/MomentCost.lean) takes the infimum over
centers first, then the lower limit as the radius grows, then the
infimum over entire holomorphic maps. The maps need no contractivity
assumption. At $p=2$ the cost agrees with the quadratic cost of 20.2.
The real-valued sequence is extended constantly from $d=1$ to index
zero. Both inverse problems minimize over positive integers.

[MomentTheta.upper](../SedenionicHopf/MomentTheta.lean) gives one
competitor in each sufficiently large dimension. Its pointwise bound
yields a common upper constant for all moments. For a general admissible
test $a$, [MomentLower.lower](../SedenionicHopf/MomentLower.lean) gives
the lower estimate with $B(a)=\pi a(0)/(2\widehat a(0))$. At the sharp
ratio $2/\sqrt{3}$ this proves (20.45) with $B=\pi/\sqrt{3}$. The
elementary Gaussian gives $B(a)=2$ unconditionally and proves positivity
of the optimal error in every finite dimension.

### Two estimates on the same centered lift

For $1\le p\le2$, [MomentCenter](../SedenionicHopf/MomentCenter.lean)
selects one center controlling the lift and the integral with weight
$W^p$. [MomentWindow.uniform](../SedenionicHopf/MomentWindow.lean)
uses an integrable inverse Fourier witness with a quantitative
$L^p$ bound. The localized commutator uses the original $L^1$ kernel
constants. [MomentRemainder.between](../SedenionicHopf/MomentRemainder.lean)
normalizes the linearization remainder by its target scale before
using the first and second powers on either side of one.

| Moment range | Annular argument | Upper bound on the loss exponent |
|---|---|---|
| $1\le p<4/3$ | [Balance the directional estimate](../SedenionicHopf/MomentSmall.lean) with power $p/(4-p)$. | $1/p+1/2$ |
| $4/3\le p\le2$ | [Pair directly](../SedenionicHopf/MomentBandPair.lean) after interpolation between the second and fourth moments of the packets. | $1/p-1/2$ |
| $2<p\le\infty$ | [Monotonicity](../SedenionicHopf/MomentCost.lean) of the normalized costs transfers the quadratic lower bound. | $0$ |

[MomentUniform.bands](../SedenionicHopf/MomentUniform.lean) includes
the Gaussian subtraction and the zero-norm case. The [weighted sum](../SedenionicHopf/MomentTransfer.lean)
and [scale comparison](../SedenionicHopf/MomentSumScale.lean) preserve
the logarithmic power. [MomentLocal.lower](../SedenionicHopf/MomentLocal.lean)
gives the estimate on a disk of radius $d^3$.
[MomentAverage.finite_radius](../SedenionicHopf/MomentAverage.lean)
retains the factor $((1-r/T)^2)^{1/p}$ for $T>r$ before taking the
lower limit. At $p=1,4/3,2,\infty$, the checked exponents are
$3/2,1/4,0,0$, respectively.

### Least dimension

[MomentMinimum](../SedenionicHopf/MomentMinimum.lean) supplies both
least positive integers for every $\varepsilon>0$ unconditionally.
Under the sharp test and with $U=\log(1/\varepsilon)$,
[Chapter20Moments.inverse_affine](../SedenionicHopf/Chapter20Moments.lean)
bounds the absolute error in the inverse formula for $E_p$ by

$$
\left|d_{\min}-\frac{U+\log U}{B}\right|
\le C_p+\frac{\gamma_p}{B}\log\log U.
$$

This implies a bounded remainder for $p\ge2$. For $1-\rho_{1,d}$,
[MomentLaw.capacity](../SedenionicHopf/MomentLaw.lean) uses the direct
logarithmic estimate of 20.17 and yields $O(\log\log U)$. The
[axiom report](../verification/2026-12-11-error-moments/Chapter20Moments.txt)
covers every new public declaration.

## Local metric reduction, Lemma 20.8

Write $T=Q^2$, $U=B_{20\sqrt n T}$ and $E=AQ^p e^{-BQ}$ for $B>0$ and
$p\in\mathbb N$. The map needs local holomorphic representatives at every
point of $U$. [The input](../SedenionicHopf/LocalMetricInput.lean) is one of

1. $(\frac{1}{|U|}\int_U\|M_f-I\|_{\mathrm{HS}}^2)^{1/2}\le E$,
2. $\frac{1}{|U|}\int_U|1-e_f|\le E$ with $M_f\le I$, or
3. $\frac{1}{|U|}\int_U|1-e_f|\le E$ with $n=1$.

The relevant integrability conditions are explicit on the open ball.
`MetricDiscrepancy.form_apply_of_lift` identifies the intrinsic Hermitian
form with the mixed Hessian of the logarithmic error divided by $\pi$.
In the quadratic case the Hilbert–Schmidt norm itself majorizes each
directional error on the unit ball in the tangent space. Integrated
variance bounds its mean. In the other cases $n|1-e_f|$ is a common
majorant by positivity of $I-M_f$ or the scalar identity.

### Weighted monotonicity

The [monotonicity proof](../SedenionicHopf/LocalEnergyMonotone.lean)
uses the following quantity at interior centers $c$ and $0<t\le 1$.

$$
m_c(t)=t^2\int_{\|y\|\le1}(1-\|y\|^2)^2 e_f(c+ty)\,dy .
$$

Let $v$ be the log squared norm of a holomorphic lift in translated
coordinates. `RadialTrace.trace_integral` integrates by parts against a
weight that vanishes together with its first derivative at the boundary.
It gives

$$
\pi n m_c(t)=\int_{\|y\|\le1}(1-\|y\|^2)\,t Dv(ty)[y]\,dy .
$$

After differentiation, add the integral of the angular derivative of
$(1-\|y\|^2)Dv(ty)[iy]$ under $y\mapsto e^{is}y$. Rotation invariance
makes this integral zero. The resulting expression is

$$
\pi n m_c'(t)=t\int_{\|y\|\le1}(1-\|y\|^2)
\bigl(D^2 v(ty)[y,y]+D^2 v(ty)[iy,iy]\bigr)\,dy\ge0 .
$$

The last inequality uses positivity of the line Laplacian. This proves
the weighted monotonicity needed for the reduction using only a local
potential and two real derivatives. The unweighted boundary identity
in the manuscript is a separate statement.

At a fixed small outer radius, the integrated trace error bounds $m_c$.
If the trace is large, maximizing the trace times the squared distance
to the boundary gives a point where it is large but locally controlled.
A first-order Taylor estimate forces a fixed minimum weighted mass at a
smaller scale. Monotonicity rules this out. The resulting
[`LocalMetricBound.uniform`](../SedenionicHopf/LocalMetricBound.lean)
depends only on the source dimension and needs no sign assumption on the
trace error.

### Polynomial losses

The chart and signed Taylor bounds now hold with a fixed radius. The
Taylor order is linear in $Q$. Evaluation at the center costs $Q^{2n}$
and the outer volume contributes $Q^{4n}$. The signed interpolation
estimate also recovers the earlier nonnegative estimate used in 20.3.
A finite product of projectors and the local Dolbeault construction
supply an initial analytic lift. Cauchy projection and the radial gauge
then cost a further $T^2$. On $B_T$ we obtain

$$
\|M_f-I\|_{\mathrm{HS}}\le C Q^{p+6n} e^{-BQ},\qquad
|\log\|G(z)\|^2-\pi\|z\|^2|\le C Q^{p+6n+4} e^{-BQ}.
$$

For fixed $n,A,B$, the same $C>0$ works for every $p$ once $Q$ is
large enough for that $p$. The theorem `uniform` quantifies over all
target dimensions at each such real scale. The theorem `lemma_20_8`
uses $Q=d^{1/n}$. The [verification record](../verification/2026-12-10-local/manifest.json)
includes the exact-rate regression audit.

## Periodic competitors

The [verification records](../verification/2026-12-10-theta/manifest.json)
cover 42 new modules and 289 new declarations. At that stage the chapter had 1,293
public declarations in 167 modules.

### Mean energy

`BallDerivative.integral_fderiv_le` differentiates an integral over a
moving ball. The overlap estimate controls the difference quotient.
If $v=\log\|F\|^2-\pi q\|x\|^2$ and $\|Dv\|\le M$,
`PeriodicPotential.mean_bound` proves

$$
\left|\frac{1}{|B(c,R)|}\int_{B(c,R)} e_F-q\right|
\le\frac{M\,\dim_{\mathbb R}V}{\pi R}.
$$

The constant is independent of the center. Periodicity gives the derivative
bound via a compact cell. A dilation by $1/\sqrt L$ changes the limiting
mean to $q/L$ and makes the projective metric contractive whenever the
initial metric is bounded by $L$. The proof retains the original supremum
over centers, and `CapacityMonotone` supplies padding in the target.

### Polarized lattices, Proposition 20.6

* `PolarizedSpan` identifies integer coordinates with the translation subgroup and obtains an attained positive minimum. `PolarizedMultiplier` and `PolarizedKernel` prove the sign relation, automorphy, Hermitian symmetry and the normalized diagonal formula.
* `PolarizedGaussian`, `SignedCosineSeries` and `PolarizedEstimates` justify summation and the actual Hessian bound. The logarithmic correction has a nonpositive gradient-square term, so the upper metric bound needs only positivity and the bound on the second derivative.
* `PolarizedReproduction` averages complex rotations using the Cauchy formula. `PolarizedUnfolding` transports the full Gaussian integral to the half-open fundamental domain. `PolarizedSections` applies the reproduction identity to the holomorphic kernel columns. Nonzero characters integrate to zero in `PolarizedTrace`.
* `PolarizedDecomposition` subtracts a normalized column times its conjugate. The residual Hermitian kernel is still idempotent and its integrated trace drops by one. Starting from trace $q^n$ gives the finite lift and preserves the common translation law. This replaces the compactness argument in the manuscript. `PolarizedCompetitors.periodic_competitors` gives actual scaled periods, contractivity and the translated-ball mean limit.
* `Chapter20Lattice.lattice_gap` gives the estimate at $q=\lfloor d^{1/n}\rfloor$ for every $d\ge1$. `proposition_20_6_lattice` also selects the actual shortest nonzero lattice vector.

In complex dimension four the eight generators have determinant one.
The 24-dimensional real witness uses a systematic binary Golay matrix.
`PolarizedGolay.weight_zero_or_ge_eight` checks the minimum weight via
one, two and three columns and the involution modulo two. The scaled
integer Gram matrix forces the unscaled squared length to be divisible
by 16. Parity and the code exclude 16 itself. Dividing all coordinates
by $\sqrt8$ gives minimum squared length four, attained by a displayed
generator. The determinant after scaling is $-1$. The imaginary pairings
are integral in both constructions. These calculations suffice for the
rates without a lattice classification theorem.

### Hexagonal curves, Proposition 20.7

`EllipticThetaSections` rewrites each residue-class sum using Jacobi theta.
`EllipticThetaFourier` proves the diagonal expansion by a bijective
reindexing and shifted Gaussian Poisson summation, including the factor
$(-1)^{dpq}$. `HexagonalShell` identifies the six modes and the gap to
the next shell. Their trigonometric minima are $-3/2$ in even degree
and $-3$ in odd degree. The tail estimates and differentiation in
`HexagonalMoments` and `HexagonalEnergy` control the logarithmic Laplacian.
`EllipticThetaMetric` uses a common holomorphic factor to put the lift in
the isotropic gauge and proves the two projective periods.

For $r_d=\exp(-\pi d/\sqrt3)$ the actual mean differs from
$1-c_d d r_d$ by at most $C d^2 r_d^2$. The capacity conclusion is
one-sided. The theta construction works for all sufficiently large $d$.
The separate uniform statement `all_degrees` permits constant maps in
the finite initial range and enlarges the common remainder bound.

### What remains in Theorem 20.1

`Chapter20SharpRates.lower_limits` proves all three lower bounds without
Fourier witnesses. The theorem `theorem_20_1_of_tests` takes real Schwartz
functions with nonnegative Fourier transform, positive transform at zero,
a prescribed origin ratio and a nonpositive tail. The pairs
(radius, origin ratio) are $(1,2/\sqrt3)$, $(\sqrt2,1)$ and $(2,1)$.
Rescaling the latter two tests is part of the proof. Their existence remains open. The separate rational planar interval follows
from `Chapter20Certificate.planar_interval`.

## Growing separation and transfer

The proof chain goes from `Chapter20ExactLift` through `Chapter20Polarization` and `Chapter20LocalGap` to `Chapter20FourierTransfer`. The capacity uses a supremum over entire holomorphic contractive maps, a limsup over radii and an inner supremum over centers, in that order. The construction of an optimizer remains a separate question.

The [local verification records](../verification/2026-12-10-transfer/manifest.json) cover 18 new modules and 86 new declarations. At that stage the chapter had 1,004 public declarations across 125 modules. The detailed argument appears below under [the main Fourier bound](#the-manuscripts-main-fourier-bound).

## Matrix mass and energy

Write $C=\int p$, $m=\int b$, $I=\int |D|^2$ and $r=\operatorname{rank}C$.
`BargmannMatrixMass` proves entrywise integrability from the trace bound, then
positivity of $C$ and $\operatorname{Tr}C=m$. `IntegratedMatrixOverlap`
uses the midpoint identity and Fubini on each matrix entry, retaining the
complex trace. `MatrixMassSpectrum` computes the two spectral moments. For
$\lambda>0$ and $d>0$ these give

$$
 \frac{\lambda^n}{d}m^2\le I=\lambda^n\operatorname{Tr}(C^2)
 \le\lambda^n m^2,\qquad \lambda^n m^2\le rI .
$$

The lower endpoint with $d$ is attained exactly for $C=(m/d)\mathrm{Id}$.
For $m>0$ the upper endpoint is attained exactly at rank one. For $r>0$
the stronger lower endpoint is attained exactly when $C^2=(m/r)C$,
since the nonzero eigenvalues must coincide. The rank inequality in Lean
is cross-multiplied, so it also covers the zero matrix.

`BargmannWindowMass.scaled_mass_eq` integrates the coherent pair kernel at
zero displacement and frequency. The resulting inner product pairs the
weighted input with the lift evaluated at $w/\lambda$. Cauchy–Schwarz,
the quadratic Young inequality and dilation give
$m\le\lambda^n M^2(\lambda-1)^{-n}$ for $\lambda>1$ under the weighted
input bound. With $S\ge1$, $\lambda=1+S^{-2}$ and $V=(S^2/2)^n$ this yields

$$
 I\le(4\lambda^3)^n M^4V^2\le32^nM^4V^2 .
$$

This proof uses the existing Gaussian kernel identities. It requires no
separate formalization of the monomial basis of the Fock space.

## Verification snapshots

The earlier exact-lift and matrix-mass continuation added **38 public declarations in 11 new modules** and makes the midpoint identity public. The [local evidence](../verification/2026-12-10-chapter20-v415/manifest.json) records the chapter build, all three affected audits and the coverage check for 918 declarations. The totals below refer to the historical snapshots at which they were measured.

The historical Fourier-transfer foundation consists of **14 modules and
216 public non-abbreviation declarations**. Its two exhaustive audits
contain 163 and 53 declarations, and all builds and audits passed with
only `propext`, `Classical.choice`, and `Quot.sound`. The
[foundation verification package](../verification/2026-12-09-chapter20/manifest.json)
records its source snapshot, compiled-module hashes, and local logs.
The published foundation commit is
`ff65d4ae85450abc3eedee45e441733998abee6c`; its
[full CI run](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48416471554/job/148705804235)
passed. These historical counts do not include the Gaussian-correlation extension.

The Lemma 20.9 extension adds **13 modules and 160 public declarations**.
The combined build of `Chapter20GaussianCorrelation` and its import closure
passed, and `AuditChapter20Gaussian.lean` covered all 160 declarations,
again using only the three standard axioms above. The
[Gaussian-correlation verification package](../verification/2026-12-10-gaussian-correlation/manifest.json)
records this local verification, completed on 10 December 2026 in the
Europe/Warsaw timezone. Its published commit is
`cf8b418a33bb48fdf7fff40fd4f405ffa0505933`. Both the
[branch full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431452845/job/148758858913)
and the
[pull-request full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48431464842/job/148758898845)
passed. The two historical extensions together comprise **27 modules
and 376 audited public declarations**.

The historical holomorphic-gauge extension adds **13 modules and 137
public declarations**, bringing that Chapter 20 snapshot to **40 modules
and 513 audited public declarations**. The final combined local build passed
without warnings, and `AuditChapter20Holomorphic.lean` exhaustively
checked all 137 declarations with only `propext`, `Classical.choice`, and
`Quot.sound`. The
[holomorphic-gauge verification package](../verification/2026-12-10-holomorphic-gauge/manifest.json)
records these results, 111 file hashes, and the unchanged 89 parent
sources. Its published head is
`baf6f7ce84f8290bf4a3f73349a42eda40e59f7c`. Both the
[branch full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48442714636/job/148798315328)
and the
[pull-request full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48442728595/job/148798364641)
passed, with their full logs checked. The merge commit is
`85d145d9dda5080f573fdb1109dda60b1eacdf9c`; its tree
`555c5717aff71f260327c87d82795d131c1e7290` is identical to the published
head's tree.

The historical Cauchy/gauge continuation adds **15 modules and 107 public
declarations**, bringing that Chapter 20 snapshot to **55 modules and
620 audited public declarations**. The combined build through
`Chapter20ExponentialGauge` passed cleanly, completing all 2,851 build
stages. The exhaustive `AuditChapter20Cauchy.lean` run also passed with
exit code zero; the checker accepted exactly 107 declarations, using only
`propext`, `Classical.choice`, and `Quot.sound`. That repository snapshot
contains **93 modules and 26 audit files**, with **1,006 audit records
covering 953 distinct declarations**. The
[Cauchy/gauge verification package](../verification/2026-12-10-cauchy-gauge/manifest.json)
records these results, 127 file hashes, and the check that all 103 parent
module and audit files are unchanged. The published PR 7 head is
`3132bba07d6308bf5fddc85863e3e25c67d4935f`, checked by the successful
[branch full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48451179001/job/148827487104).
The successful
[PR full CI](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/48451188657/job/148827521175)
checked synthetic merge `b926c82c984203ad53eb4890824e575622eb7f8f`.
Both trees are `73e53a5d57012e4130de11d46f6ef029d70785c4`; PR 7 remains
an open draft and these CI records do not imply that it was merged.

The lift-and-mean continuation adds **41 modules and 259 public
declarations**, bringing Chapter 20 to **96 modules and 879 public
declarations**. The complete repository selection is **134 source
modules and 27 audit files**, with **1,265 printed records covering
1,212 distinct declarations**. `AuditChapter20LiftMean.lean` selects
every new public declaration exactly once. The combined local proof
build through `Chapter20NearlyFlatLift` completed with exit code zero
and no warnings. The exhaustive Lean audit and its exact-source checker
both passed with exit code zero: **259 of 259 records**, using only
`propext`, `Classical.choice`, and `Quot.sound`. The independent coverage
gate also passed for all **879 public declarations in 96 Chapter 20
modules**. The
[lift-and-mean verification package](../verification/2026-12-10-lift-and-mean/manifest.json)
tracks its exhaustive audit, **169 source/configuration/script hashes**,
and parent-CI receipts. All
**119 parent module and audit sources** are unchanged. The three key
construction theorems for the smooth frame, actual Dolbeault potential
and initial analytic lift have also been checked with `#print axioms`,
which reports only `propext`, `Classical.choice`, and `Quot.sound`.
The [verification ledger](../VERIFICATION.md) separates the snapshots.

The integral version of v4.13 contains **43 numbered results, 20.1--20.43**.
The last result is Corollary 20.43, not an unnumbered consequence of
Theorem 20.42. Both the supplied integral PDF and the TeX agree on this
numbering. The two Chapter 20 input files contain no uses of the preamble's
`\resulthead` macro and hence no additional lettered results.

## Source snapshots

The integral wrapper defines `FullFourier` and inputs the main manuscript.
The main file introduces Section 20 at line 18294 and inputs
`Fourier_results.tex` followed by `Fourier_transfer.tex`. The compact
version instead inputs `Compact_readouts.tex`; it is not the source of the
original 43-result map.

These are SHA-256 hashes of the files actually read from the uploaded v4.13
source bundle on 9 December 2026:

| File in source bundle | SHA-256 |
|---|---|
| `Sedenionic_Hopf_Geometry_v4_13.tex` | `56e66912330f19b1aaaa2ee47765f479ae7e26bedc49a60afbde1d75ee1a3044` |
| `Sedenionic_Hopf_Geometry_v4_13_integral.tex` | `134df7daa30204c4a994d8fef2662242ec677cbbf9eb002cfba54e9444ba48fb` |
| `Fourier_results.tex` | `6c9872c8b326bccc7d8781630514083cc4271b441444c7baf3753bce58cc4e78` |
| `Fourier_transfer.tex` | `7de2a95f610887bc9e2e0d78477852a90b2832ad2314b0a1fb4e69d96f5f3adb` |
| `checks/verify_lp33.py` | `d3c182cf0e62a9053cb30c7eae1dfd247fd9a54cc00bda21d7eb10e818b9a5e8` |

The historical proof notes use the v4.13 line numbers. The numbered-result table below uses **v4.15**. `R` denotes `Fourier_results.tex` and `T` denotes `Fourier_transfer.tex`. Each location points to the first line of its statement. The additional results use the manuscript's `\resulthead` macro.

| v4.15 input | SHA-256 |
|---|---|
| `Fourier_results.tex` | `607c247dfd5351b1b73931e98bf8bd704f8feb91e11d1a499930c230497fe9d1` |
| `Fourier_transfer.tex` | `2c47a3ed8f0ce644a1c9de59f8b2b41c6390369ff58e3629efffc05d5c500bb9` |

## Fourier-transfer foundation: 14 modules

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

The table records the historical foundation. Its combined build of
`ExponentialKernel`, `LocalFourierObstruction`, and
`GaussianFourierCertificate`, its exhaustive axiom audits, and its published
CI outcome are recorded above. The completed Lemma 20.9 extension is
described separately below.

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
every positive complex source dimension. The holomorphic polarization,
harmonic gauge construction, and local projective-map argument connecting
an exactly flat metric to this kernel are now proved in the
holomorphic-gauge extension described below. The averaging step is now complete for the capacity upper bound. Compactness and attainment remain separate.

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
`FourierScaling`, `GaussianOverlap`, and `LocalFourierObstruction`. The holomorphic bound is supplied by `Chapter20LocalGap.eventually_field`.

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

The integral theorem takes the following estimate for almost every pair in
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

The integral theorem applies to measurable coordinate fields. For the application to 20.5, `BallFourierBridge` extends the local field by zero and obtains the almost-everywhere hypotheses from a pointwise estimate on the observation ball. The proof of `Chapter20LocalGap.eventually_local_gap` uses this implication with the field supplied by 20.3 and 20.4.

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
`LocalFourierObstruction` derive its quantitative integral consequences. Lemma 20.4 and `FourierSeparation.eventually_overlap` establish that hypothesis for 20.5. All norms in that bridge are the existing Euclidean norms, and the
Fourier phase and Gaussian normalization are consistent throughout. This
review concerns mathematical scope. The verification records above
identify the completed local builds and axiom audits; publication and
remote CI remain distinct integration checks.

## Completed Lemma 20.9: actual Gaussian correlation

The source is `lem:gauss33` at R:694, with the Bargmann construction
introduced at R:669. The complete application is
`Chapter20GaussianCorrelation.lemma_20_9`, its literal complex-space
specialization is `lemma_20_9_complex`, and the contextual window bound is
`window_deconvolved_norm_sq_integral_le`. The application module and its
entire import closure have passed the local build and exhaustive axiom
audit described above.

### Input and exact objects

On the existing Euclidean space `EuclideanSpace ℂ (Fin n)`, take `T >= 0`,
`lambda > 0`, and a vector `G` with `d` complex coordinates, each integrable
with respect to Lebesgue measure restricted to `B_T(0)`. These are
hypotheses on the input. No transform identity, spectral integrability,
or estimate on the output is assumed.

`ComplexStructure.canonical n` is multiplication by `i`. Its real inner
product, norm, topology, Borel measurable structure, and Lebesgue measure
are the existing Euclidean ones. `hermitian_eq_sum` proves agreement with
the manuscript's convention, linear in the first argument. The actual
function in `BargmannLift.lift` is therefore

\[
 F(z)=\int_{B_T(0)}
       e^{\pi\sum_jz_j\overline{w_j}}G(w)e^{-\pi\|w\|^2}\,dw.
\]

The coordinate definition is proved equal to a single Bochner integral
in the Euclidean target `C^d`. In particular, its target norm is the sum
of squared coordinate moduli, followed by the square root, rather than
the supremum norm on a function type.

The matrix and spectral definitions are exactly

\[
 p(x)=e^{-\pi\lambda\|x\|^2}F(x)F(x)^*,\qquad
 b(x)=\operatorname{Tr}p(x),\qquad
 D(\xi)=e^{\pi\|\xi\|^2/(2\lambda)}\widehat b(\xi).
\]

Here `matrixField` uses the actual outer product, with the displayed
Gaussian weight. The trace is proved real and nonnegative. It is not
normalized to trace one. The Fourier transform is Mathlib's actual
Lebesgue Fourier integral with phase `exp(-2 pi i <x,xi>)`; `D` is a
complex-valued amplitude.

The correlation is also literal:

\[
 K(x,h)=e^{\pi i\lambda x\cdot Jh
              -\pi\lambda(\|x\|^2+\|h\|^2/4)}
              F(x-h/2)^*F(x+h/2),\qquad Jh=ih.
\]

### Verified conclusions

The public bundle proves `b` is integrable and `|D|^2` is integrable,
as well as both identities, for every displacement and frequency:

\[
 \mathcal F_xK(\xi,h)
 =D(\xi)e^{-\pi\|\xi-\lambda Jh\|^2/(2\lambda)},
\]

\[
 \int\operatorname{Tr}\bigl(p(x+h/2)p(x-h/2)\bigr)\,dx
 =\int|D(\xi)|^2e^{-\pi\lambda\|h+J\xi/\lambda\|^2}\,d\xi.
\]

The second statement is available with the literal complex matrix trace,
not only its real part; `trace_matrixField_mul` proves that taking the
real part loses no information. The same application proves the sharp
total integral estimate

\[
 \int|D(\xi)|^2\,d\xi
 \le\lambda^n\left(\int b(x)\,dx\right)^2.
\]

The source's hypotheses on the holomorphic lift are stronger than the
componentwise `L1` condition needed for these identities. The result
therefore applies to the actual construction for arbitrary suitable
input, including the manuscript's lift. It is not a specialization to
constant input or a finite sum substituted for the displayed integral.

### Explicit contextual `O(Vwindow²)` bound

For `S >= 1`, set

\[
 \lambda=1+S^{-2},\qquad
 V_{\mathrm{window}}=(S^2/2)^n.
\]

Suppose `M >= 0` bounds the actual weighted Euclidean norm of the input
almost everywhere on the input ball:

\[
 \|G(w)\|e^{-\pi\|w\|^2/2}\le M.
\]

The proof uses the norm of the vector Bochner integral to obtain

\[
 \|F(x)\|e^{-\pi\|x\|^2/2}\le2^nM,
 \qquad \int b\le8^nM^2V_{\mathrm{window}}.
\]

It then proves the explicit chain

\[
 \int|D|^2
 \le\lambda^n\left(\int b\right)^2
 \le128^nM^4V_{\mathrm{window}}^2.
\]

The constant depends only on `n` and `M`. It is independent of the target
dimension `d`, input radius `T`, window size `S >= 1`, and input `G`
satisfying the same bound. Thus it gives the manuscript's contextual
`O(Vwindow²)` for any family with a uniform input bound `M`; uniformity
is stated explicitly rather than hidden in an asymptotic notation.

### Proof route and module boundary

| New module | Role in the complete lemma |
|---|---|
| `ComplexStructure` | Orthogonal complex structure, its real/Hermitian identities, and the concrete `Jz = iz` specialization. |
| `GaussianLinearSource` | Actual Gaussian integration with independent real and imaginary linear sources. |
| `BargmannKernel` | Exact Fourier formula and displacement covariance for each literal elementary source pair. |
| `FourierParameterIntegral` | Fourier transformation through a parameter integral, justified by joint absolute integrability. |
| `BargmannIntegral` | Actual scalar and vector Bargmann integrals, continuity, bounds, and the product expansion. |
| `BargmannPairIntegral` | Integration of the computed pair formula against the two actual source functions. |
| `BargmannKernelBounds` | Gaussian spectral domination derived from the exact pair transform. |
| `BargmannSpectral` | Integrability of the actual pair transforms and their Gaussian-renormalized amplitudes and squares. |
| `ParsevalL1` | Parseval and square integrability from continuous `L1` Fourier inversion and Fubini. |
| `GaussianCorrelationConsequences` | The actual matrix, trace, correlation, and spectral definitions; trace identities, Parseval consequence, and total mass estimate. |
| `BargmannCorrelation` | Assembly for actual vector Bargmann integrals, discharging every analytic hypothesis of the consequence lemmas. |
| `BargmannLift` | Literal restriction to the source ball and Gaussian input weight; Euclidean-vector bound and the uniform window constants. |
| `Chapter20GaussianCorrelation` | The complete public theorem, the actual `C^n` specialization, and the explicit contextual window bound. |

The first identity is proved by expanding the two actual source
integrals, applying the mixed-source Gaussian formula, and cancelling
the displacement terms. No contour-shift theorem or assumed correlation
is used. The required spatial and spectral integrability is derived
before applying Fourier Fubini and Parseval. The total estimate follows
from the proved matrix inequality `Tr(p(z)p(w)) <= b(z)b(w)`, translation
invariance, and the Gaussian mass `lambda^(-n)`.

The generic consequence lemmas accept a Fourier identity as a premise,
but the final application supplies that premise from the actual
Bargmann-kernel calculation. Its public hypotheses contain no such
identity. Likewise, the `L1` and squared-integrability hypotheses of
those helpers are discharged by `BargmannSpectral` and
`BargmannCorrelation`.

Lemma 20.8 supplies the near-flat lift. The localization proof now
derives the input bound with $M=2$ and applies the improved window estimate
to its actual extension.

## Holomorphic gauges and the qualitative flat-metric obstruction

This extension addresses the opening unnumbered flatness argument at R:62
and concrete parts of the gauge mechanism in 20.3, R:159. Its complete
qualitative application is `Chapter20HolomorphicGauge.no_flat_projective_map_on_ball`;
`exists_nonflat_projective_point` is the corresponding pointwise corollary.
It uses the actual projectivization, an explicit local affine-chart model,
and the existing complex Euclidean norms. It does not declare a global
complex-manifold structure or a differential two-form on projective space.

### Public module boundary

| New module | Public declarations | Mathematical content |
|---|---:|---|
| `HolomorphicPolarization` | 9 | Conjugate reflection and identity theorems; the exact Gaussian diagonal determines its polarized kernel and is impossible for a finite holomorphic coordinate family. |
| `HolomorphicRadialGauge` | 19 | The actual radial integral of a complex linear form; holomorphicity and the quantitative real-potential estimate from the real derivative defect. |
| `ComplexHarmonic` | 11 | The real Laplacian and Wirtinger derivative; a real `C²` harmonic function has a constructed holomorphic real-part primitive on a disk. |
| `HolomorphicGauge` | 10 | The explicit exponential change of homogeneous coordinates, its norm and logarithmic norm, nonvanishing, and equality in the actual projectivization. |
| `FubiniStudyPotential` | 9 | First and second real derivatives of `log ‖F‖²`; cancellation of the complex second derivative in the Laplacian and the resulting Gram formula. |
| `LaplacianCalculus` | 10 | Locality and linearity of the actual Laplacian, `Δ ‖z‖² = 4`, the flat-potential subtraction formula, and harmonicity of a holomorphic scalar function's real part. |
| `FubiniStudyMetric` | 9 | The actual normalized Laplacian density, its Gram formula and positivity, and invariance under holomorphic scale and equality of projective values. |
| `DirectionalFubiniStudy` | 9 | The directional Gram expression is the actual normalized Laplacian on an affine complex line and is independent of the chosen local holomorphic lift. |
| `ProjectiveHolomorphic` | 7 | Local homogeneous lifts, their equivalence to normalized affine-chart lifts, and independence of intrinsic pointwise flatness from the lift. |
| `ControlledHolomorphicGauge` | 9 | The explicit final radial gauge, with logarithmic-norm error at most `ε ‖z‖` from a given actual derivative-defect estimate. |
| `CauchyProjection` | 10 | The actual boundary Cauchy projection, analyticity for circle-integrable input, interior operator bounds, and reproduction of holomorphic input. |
| `CauchyProjectionError` | 9 | A central Cauchy--Pompeiu estimate for actual real `C¹` input, with error at most `2 R ε` at the center. |
| `Chapter20HolomorphicGauge` | 16 | Construction of the exactly normalized lift from a flat actual metric, its finite-dimensional contradiction, and the final statements for locally holomorphic projective maps. |
| **Total** | **137** | **13 modules; the declarations include definitions as well as theorems.** |

### Actual local projective maps and their metric

`ProjectiveHolomorphic.HasHolomorphicLiftAt f x` means that on an actual
open neighborhood of `x`, the values of

\[
 f:\mathbb C^n\longrightarrow
       \operatorname{Projectivization}_{\mathbb C}(\mathbb C^d)
\]

are represented by a nonzero complex-differentiable homogeneous vector
`F`. The theorem `hasHolomorphicLiftAt_iff_normalized` proves equivalence
to the affine-chart formulation `L(F(y)) = 1`, with one fixed complex
continuous linear functional `L`. The forward implication constructs
`L` and divides the lift by `L(F)` on a smaller neighborhood where this
denominator is nonzero. No global homogeneous lift is assumed or chosen.

For `ψ = log ‖F‖²`, the planar definitions and proved formula are

\[
 \Delta\psi=D_{\mathbb R}^{\,2}\psi[1,1]
                 +D_{\mathbb R}^{\,2}\psi[i,i],\qquad
 m_F=\frac{\Delta\psi}{4\pi}
     =\frac{\|F'\|^2\|F\|^2-|\langle F,F'\rangle|^2}
            {\pi\|F\|^4}.
\]

The Laplacian is defined by the real second Fréchet derivative. The Gram
formula is a consequence of differentiating the actual logarithmic norm;
it is not a definition of those derivatives. In higher source dimension,
`directionalMetric F x u` uses `DF(x)[u]` in the same Gram expression.
`metricDensity_affine_line_eq` proves that this is precisely the planar
density of `ζ ↦ F(x + ζ u)`. In the source normalization,

\[
 \Delta_\zeta\bigl(\pi\|x+\zeta u\|^2\bigr)=4\pi\|u\|^2,
\]

so directional flatness is `directionalMetric F x u = ‖u‖²`.
All final finite-dimensional source and target norms are the existing
`EuclideanSpace ℂ (Fin n)` and `EuclideanSpace ℂ (Fin d)` norms.

Metric invariance under two lifts of the same actual projective map is
proved by constructing a local holomorphic scale as a quotient of a
fixed functional applied to the two lifts. `HasFlatMetricAt f x` can
therefore be checked in any local holomorphic lift, by
`hasFlatMetricAt_iff_of_lift`. This is an explicit affine-chart
presentation of the metric, not an asserted identification with an
independently formalized global manifold two-form.

### Completed qualitative contradiction

On a disk, the hypothesis `m_F = 1` makes the actual function

\[
 v(z)=\log\|F(z)\|^2-\pi|z|^2
\]

real `C²` and harmonic. `ComplexHarmonic` constructs its Wirtinger
derivative from the actual real derivative, proves it holomorphic, and
integrates it radially to obtain `H`, with `H(0) = 0` and
`v(z) = v(0) + 2 Re H(z)`. The explicitly constructed gauge

\[
 G(z)=e^{-v(0)/2-H(z)}F(z)
\]

is holomorphic, nonzero, represents the same projective values, and has
`‖G(z)‖² = exp(π |z|²)`. Thus the Gaussian normalization is a conclusion,
not an input to the final no-flat-metric theorem. Separate identity
theorems then give the actual polarized kernel on a smaller disk,

\[
 \sum_jG_j(z)\overline{G_j(w)}=e^{\pi z\bar w}.
\]

The previously proved exponential-kernel rank obstruction gives the
contradiction. Restriction to one actual unit coordinate line handles
every positive complex source dimension.

The final `no_flat_projective_map_on_ball` states that, for `n >= 1`,
`R > 0`, and any finite `d`, there is no actual projective-valued map
whose `HasFlatMetricAt` property holds throughout `B_R(0)`. Its proof
selects one local lift near zero, shrinks to a ball, and uses the proved
independence from the lift to transfer all pointwise flatness statements
to that one lift. It never assumes a lift on the original large ball.

For a map satisfying `HasHolomorphicLiftAt` at every point of the ball,
`exists_nonflat_projective_point` supplies a point with a local
holomorphic lift at which `HasFlatMetricAt` fails. The holomorphicity
hypothesis ensures that this is genuine metric nonflatness, rather than
merely the absence of a local lift. The Fourier transfer argument now supplies a quantitative local bound and proves a strict capacity gap in every positive dimension. The compactness and attainment statements in the introduction are outside this argument.

### The actual Cauchy projection and its central error

`CauchyProjection.projection` is the literal operator

\[
 P_Rh(z)=\frac1{2\pi i}\oint_{|\zeta|=R}
                    (\zeta-z)^{-1}h(\zeta)\,d\zeta.
\]

For circle-integrable input in a complete complex normed space, the
operator is analytic on `B_R(0)`. If `‖h‖ <= M` on the circle, then

\[
 \|P_Rh(z)\|\le\frac{R}{R-r}M
 \quad(\|z\|\le r<R).
\]

In particular, the projection on radius `2 R` has operator bound `2`
when evaluated at distance at most `R`. It reproduces a holomorphic
input that is continuous on the closed disk.

The error module defines the actual antiholomorphic derivative by

\[
 \bar\partial h(z)=\frac12\bigl(D_{\mathbb R}h(z)[1]
                                      +iD_{\mathbb R}h(z)[i]\bigr).
\]

Suppose `R > 0`, `ε >= 0`, `h` is real `C¹` on an open neighborhood of
the closed disk, and `‖barDerivative h z‖ <= ε` throughout that closed
disk. The theorems `norm_projection_sub_center_le` and
`norm_center_sub_projection_le` prove

\[
 \|P_Rh(0)-h(0)\|=\|h(0)-P_Rh(0)\|\le2R\varepsilon.
\]

The proof uses the real Green formula on a logarithmic rectangle to
compare two concentric boundary projections, then shrinks the inner
circle using continuity at zero. The relevant integrability follows
from the real `C¹` input; a projection-error identity is not assumed.
These historical theorems record the center case. The Cauchy/gauge
continuation below now proves the same bound at every interior point for
the same fixed boundary operator and carries out the finite polydisk
iteration required in 20.3.

### The completed final quantitative radial step

`ControlledHolomorphicGauge` works with a finite-dimensional complex
inner-product source and a complete complex inner-product target. Let
`F` be analytic and nonzero on the ball, and let `g` be an analytic
function with values in complex continuous linear forms. For the actual
potential error

\[
 v_F(x)=\log\|F(x)\|^2-\pi\|x\|^2,
\]

assume the real derivative-defect bound

\[
 |D_{\mathbb R}v_F(x)[w]-2\Re(g(x)(w))|
     \le\varepsilon\|w\|
 \quad\text{for every }x\in B_R(0)\text{ and every }w.
\]

The regularity of `v_F` is derived from `F`; it is not an additional
assumed potential. The functions

\[
 H(z)=\int_0^1g(tz)(z)\,dt,\qquad
 G(z)=e^{-v_F(0)/2-H(z)}F(z)
\]

are actual definitions. The bundle `exists_controlled_lift` proves that
`G` is holomorphic, nonzero, has exactly the same projective values as
`F`, and satisfies

\[
 \left|\log\|G(z)\|^2-\pi\|z\|^2\right|
     \le\varepsilon\|z\|.
\]

No closedness of the input form `g` is required. The form `g` and its
derivative-defect estimate are inputs to this final radial step; neither
a correcting holomorphic function `H` nor the normalized output is
assumed. The continuation below constructs this input form from the
actual mixed Hessian and derives that Hessian bound from the actual
pointwise metric deficit.

## Pointwise metric deficit to an explicit controlled lift

The Cauchy/gauge continuation completes the latter part of the proof of
20.3 at R:224--248. It includes the metric-to-Hessian calculation, full
interior Cauchy error, finite coordinate iteration, joint holomorphic
regularity, the radial normalization, and absorption of a polynomial
factor into a slower exponential. In these earlier component theorems,
the initial analytic nonzero lift and the pointwise deficit bound are
explicit inputs. The lift-and-mean construction below now derives both
inputs from the original projective-map hypotheses.

### Public module boundary: 15 modules

| New module | Public declarations | Mathematical content |
|---|---:|---|
| `CauchyInteriorError` | 4 | Error at every interior point for the same fixed boundary circle, obtained from the actual antiholomorphic derivative. |
| `CauchyParameter` | 13 | Parametric continuity, differentiation under the actual circle integral, joint derivative formulas, and complex `C¹` regularity. |
| `CauchyPolydisk` | 16 | Literal finite coordinate iteration, continuity, operator bound `2^n`, and error `4 R (2^n - 1) ε`. |
| `CauchyPolydiskAnalytic` | 4 | Joint complex differentiability and complex `C¹` regularity of the iterated projection from continuous boundary data. |
| `WirtingerCovector` | 10 | The actual complex covector `∂v` from the real Fréchet derivative, its norm, regularity, and real derivative identity. |
| `MixedComplexHessian` | 6 | The actual mixed Hessian, its Hermitian symmetry, and its equality with the antiholomorphic derivative of the covector on affine complex lines. |
| `EuclideanWirtinger` | 6 | Coordinate slices of the actual Euclidean covector and their antiholomorphic derivative estimates. |
| `ProjectedCovector` | 7 | The actual projected covector field and its Euclidean operator-norm approximation from a mixed-Hessian bound. |
| `ControlledCovectorGauge` | 3 | The holomorphic radial normalization and its norm error from a covector operator-norm approximation. |
| `FubiniStudyHessian` | 7 | Exact identities between the actual mixed Hessian, affine-line Laplacian, and directional Fubini--Study metric. |
| `HermitianTraceBound` | 6 | The actual normalized energy and trace deficit, positivity, and an explicit Euclidean covector bound from that trace. |
| `Chapter20CauchyGauge` | 9 | The explicit Cauchy/radial gauge from an actual mixed-Hessian bound, with error `8 (2^n - 1) R² η`. |
| `Chapter20PointwiseGauge` | 4 | The constructed lift from the actual pointwise metric deficit, with constant `16 π n² (2^n - 1)`. |
| `ExponentialAbsorption` | 8 | Real-power/exponential limits and target-dimension thresholds uniform over families sharing a common error bound. |
| `Chapter20ExponentialGauge` | 4 | Gaussian normalization with a dimension threshold chosen before the domain and actual lift. |
| **Total** | **107** | **15 modules; definitions are included and abbreviations are excluded.** |

### Actual input metric, covector, and Hessian

Let `V = EuclideanSpace ℂ (Fin n)`, with `n >= 1`, and let `E` be a
complete complex inner-product space. Suppose that `U` is an open
neighborhood of the closed coordinate polydisk of radius `2 R`, where
`R > 0`, and that `F : V → E` is analytic and nonzero throughout `U`.
Write `e_j` for the standard unit coordinate vectors. The definitions
`energyDensity` and `traceDeficit` use the actual directional metric:

\[
 e_F(x)=\frac1n\sum_{j=1}^n m_F(x;e_j),\qquad
 \delta_F(x)=1-e_F(x),\qquad
 \operatorname{traceDeficit}_F(x)=n\delta_F(x).
\]

Here `m_F(x;u)` is `DirectionalFubiniStudy.directionalMetric F x u`,
computed from the actual complex Fréchet derivative of `F`. Its
invariance under a change of nonzero holomorphic lift was proved in the
preceding extension. The new input conditions, throughout the closed
polydisk of radius `2 R`, are

\[
 m_F(x;u)\le\|u\|^2\quad\text{for every }u,\qquad
 \delta_F(x)\le\varepsilon,\qquad \varepsilon\ge0.
\]

For `v = log ‖F‖² - π ‖x‖²`, real `C²` regularity follows from the
analytic nonzero lift. `WirtingerCovector.covector` is the actual
continuous complex-linear form

\[
 \alpha_v(x)(w)=\frac12\bigl(D_{\mathbb R}v(x)[w]
                          -iD_{\mathbb R}v(x)[iw]\bigr),\qquad
 D_{\mathbb R}v(x)[w]=2\Re\alpha_v(x)(w).
\]

The mixed Hessian is defined from the real second Fréchet derivative,
with the factor `1/4` and the usual antiholomorphic first direction.
The proved identity `barDerivative_affine_line_covector_apply` is

\[
 \bar\partial_\zeta\bigl(\alpha_v(x+\zeta u)\bigr)(w)
       =H_v(x+\zeta u;u,w).
\]

The metric calculation gives the exact diagonal relation

\[
 H_v(x;u,u)=\pi\bigl(m_F(x;u)-\|u\|^2\bigr).
\]

Consequently, `-H_v` is a positive Hermitian form with actual trace
`π n δ_F`. Elementary polarization and the Euclidean coordinate norm
bound then prove

\[
 |H_v(x;e_j,w)|\le2\pi n^2\varepsilon\,\|w\|.
\]

This estimate is deliberately not the optimal trace-to-operator bound;
its explicit constant depends only on the source dimension. The target
dimension does not occur. The norm on the covector space is the actual
operator norm on `V →L[ℂ] ℂ`. Passing through `Fin n → ℂ` to perform
coordinate integrals changes the presentation of the source coordinates,
not the Euclidean norm used for covector values.

### Full interior projection and finite iteration

`CauchyInteriorError.norm_projection_sub_le` proves that for actual real
`C¹` data on a neighborhood of the closed disk, with
`‖barDerivative h‖ <= η` there,

\[
 \|P_Lh(z)-h(z)\|\le2L\eta\qquad(\|z\|<L).
\]

The boundary circle remains fixed as `z` varies. The proof contracts
that circle toward the evaluation point and uses the real fundamental
theorem of calculus and Fubini; the tangential derivative integrates to
zero by periodicity. The hypotheses provide the regularity and
integrability used in these steps. No Cauchy--Pompeiu error identity is
assumed.

`CauchyPolydisk.projection` recursively applies the actual boundary
Cauchy integrals, one coordinate at a time. On the inner closed
polydisk of radius `R`, the radius-`2 R` projection has operator bound
`2` in each coordinate. Its proved finite iteration estimate is

\[
 \|P_1\cdots P_n h(z)-h(z)\|
       \le4R(2^n-1)\eta,
\]

assuming the actual coordinate antiholomorphic derivatives of `h` are
bounded by `η` on the closed polydisk of radius `2 R`. The proof uses
the appropriate intermediate domains, with preceding coordinates on
their outer circles and the remaining evaluation coordinates in the
inner polydisk.

`CauchyParameter` proves joint differentiation and continuity for the
actual parameter-dependent integrals.
`CauchyPolydiskAnalytic.contDiffOn_projection` then proves complex `C¹`
regularity on the open polydisk from continuous original data on the
closed polydisk. In particular, holomorphicity of the output is proved;
the original field need not be holomorphic. For the actual covector,

\[
 g=P_1\cdots P_n\alpha_v,\qquad
 \|g(z)-\alpha_v(z)\|\le4R(2^n-1)\eta.
\]

### Constructed lift and explicit error

`Chapter20CauchyGauge.cauchyGauge` uses this actual projected field in
the radial definitions

\[
 H(z)=\int_0^1g(tz)(z)\,dt,\qquad
 G(z)=e^{-v(0)/2-H(z)}F(z).
\]

The resulting `G` is complex differentiable and nonzero on the
Euclidean ball `B_R(0)`, and its actual `Projectivization` equals that
of `F` at every point of the ball. No closedness of `g` is required.
The real derivative identity for `α_v` and the radial integral give

\[
 \left|\log\|G(z)\|^2-\pi\|z\|^2\right|
   \le8(2^n-1)R^2\eta.
\]

Substituting the proved metric-to-Hessian bound
`η = 2 π n² ε`,
`Chapter20PointwiseGauge.exists_controlled_lift_of_pointwise_deficit`
concludes

\[
 \boxed{\left|\log\|G(z)\|^2-\pi\|z\|^2\right|
       \le C_nR^2\varepsilon,\qquad
       C_n=16\pi n^2(2^n-1).}
\]

The direct mixed-Hessian theorem also handles `n = 0`, where the source
is a singleton and the error is zero. The normalized energy statements
require `n >= 1`, as their energy definition divides by `n`.

### A uniform target-dimension threshold

`ExponentialAbsorption.dimensionScale n d` is the literal real power
`Q = d^(1/n)`. For positive `n`, this scale tends to positive infinity
as the natural target dimension `d` increases. The actual asymptotic
limit of `Q^s exp(-(b-a) Q)` proves absorption of every fixed real-power
factor when `a < b`.

The theorem
`Chapter20ExponentialGauge.exists_uniform_dimension_threshold` fixes
`n >= 1`, `C >= 0`, real `s`, and `a < b`, and chooses a natural
`d₀ >= 1` before the domain `U` or lift `F`. For every `d >= d₀`, set

\[
 Q=d^{1/n},\qquad R=Q^2.
\]

For every analytic nonzero lift `F : ℂ^n → ℂ^d` on an open
neighborhood of the closed polydisk of radius `2 R`, satisfying
contractivity and the common pointwise bound

\[
 \delta_F(x)\le C Q^s e^{-bQ}
\]

on that polydisk, the constructed normalization satisfies

\[
 \left|\log\|G(z)\|^2-\pi\|z\|^2\right|
 \le C_nC Q^{s+4}e^{-bQ}\le e^{-aQ}
 \quad(z\in B_{Q^2}(0)).
\]

The threshold depends only on `n, C, s, a, b`. It is uniform in both
the chosen domain and the lift; an eventual inequality is not an input
hypothesis. The manuscript's range `0 < a < b` is a specialization of
the proved condition `a < b`. This closes the final polynomial-factor
absorption step once the common pointwise deficit bound is available.

## Main conclusion of Lemma 20.3: constructed lift and original mean condition

`Chapter20NearlyFlatLift.lemma_20_3_main` proves the principal assertion
at R:159--169. Fix `n >= 1` and `0 < a < b`. It chooses a natural
`d₀ >= 1` before the actual target dimension and map. For every `d >= d₀`
and every

\[
 f:\mathbb C^n\longrightarrow\mathbb{CP}^{d-1},\qquad
 Q=d^{1/n},\qquad R=Q^2,
\]

assume actual local holomorphic representatives, the actual directional
metric bound `f*ω_FS <= ω_flat`, and

\[
 \operatorname{meanDeficit}(f,10\sqrt n\,Q^2)
 =\frac{\int_{B_{10\sqrt n\,Q^2}}(1-e_f)}{|B_{10\sqrt n\,Q^2}|}
 \le e^{-bQ}.
\]

The conclusion is a constructed nonzero holomorphic homogeneous lift
`G` on the actual Euclidean ball `B_(Q²)(0)`, with its equality to `f` in
Mathlib projectivization, satisfying

\[
 \left|\log\|G(z)\|^2-\pi\|z\|^2\right|\le e^{-aQ}.
\]

The threshold is uniform in `f` and `d`. `HasGaussianLift` packages only
the output: differentiability, nonvanishing, equality of projective
values, and the displayed error. It is not an input assumption. The
original hypotheses do not supply a global lift, a pointwise estimate,
a Taylor bound, or a solved differential equation.

### Public module boundary: 41 modules

The new modules separate the actual analytic constructions from their
final assembly. The [exhaustive audit source](../AuditChapter20LiftMean.lean)
lists every public declaration by name, including definitions and
instances and excluding type abbreviations.

| Proof stage | Modules | Public declarations | Main source boundaries |
|---|---:|---:|---|
| Intrinsic projectors and uniform charts | 4 | 41 | `UniformProjectiveChart`, `UniformProjectiveDifferential`, `UniformProjectiveLocal`, `UniformProjectiveRadius`. |
| Multivariate holomorphic-to-analytic theorem | 3 | 33 | `CauchyBoundaryOperator`, `CauchyPolydiskPowerSeries`, `FiniteDimensionalHolomorphic`. |
| Intrinsic deficit and actual analytic Taylor bounds | 6 | 40 | The four `AnalyticMetricDeficit` modules, `ProjectiveMetric`, `ProjectiveDeficitTaylor`. |
| Fixed-order polynomial and mean estimates | 4 | 22 | `PolynomialMeanBound`, `AnalyticTaylorBound`, `PolynomialMeanBall`, `PolynomialMeanDecay`. |
| Original mean condition and Euclidean domains | 2 | 8 | `Chapter20MeanGeometry`, `Chapter20MeanDeficit`. |
| Constructed smooth frame and coordinate transport | 3 | 17 | `SmoothProjectiveFrame`, `GlobalProjectiveFrame`, `GlobalProjectiveLiftTransport`. |
| Actual Dolbeault calculus and closed frame form | 5 | 38 | `DolbeaultDerivative`, `DolbeaultCalculus`, `DolbeaultDirections`, `DolbeaultMaps`, `DolbeaultFrameForm`. |
| Coordinate integration and finite elimination | 4 | 24 | `DolbeaultCoordinates`, `DolbeaultFiniteElimination`, `DolbeaultCoordinatePrimitive`, `DolbeaultPolydisk`. |
| Compact parameter integration | 2 | 6 | `CompactParameterIntegral`, `CompactDolbeaultIntegral`. |
| Actual scalar Cauchy--Green operator | 5 | 25 | `CauchyGreenKernel`, `CauchyGreenFTC`, `CauchyGreenRegularity`, `CauchyGreenInverse`, `CauchyGreenParameter`. |
| Final initial analytic homogeneous lift | 2 | 3 | `GlobalProjectiveLiftSpace`, `GlobalProjectiveLift`. |
| Main conclusion of Lemma 20.3 | 1 | 2 | `Chapter20NearlyFlatLift`. |
| **Total** | **41** | **259** | **Exact public-declaration coverage in `AuditChapter20LiftMean.lean`.** |

### Uniform charts and the actual intrinsic deficit

`UniformProjectiveChart` defines the intrinsic rank-one orthogonal
projector onto each actual projective line. Its normalized homogeneous
formula is proved from the submodule orthogonal projection. The actual
Fréchet derivative and the contractive metric bound give

\[
 \|P(f(x))-P(f(y))\|\le2\sqrt\pi\,\|x-y\|.
\]

`UniformProjectiveRadius.exists_uniform_affine_chart` therefore supplies
at every center a chart `f = [e+g]` on the common radius
`ρ = 1/(16*sqrt(pi))`, with `norm e = 1`, `g(center) = 0`, `g` orthogonal
to `e`, and `norm g <= 1/2`. The radius and vector norm bound do not
depend on the target dimension. Actual local representatives prove the
normalized chart's complex differentiability.

`ProjectiveMetric.projectiveDeficit` is the actual normalized deficit
of an original projective map. Its choice of local lift is proved
irrelevant: `projectiveDeficit_eq_of_lift` identifies it with
`1 - HermitianTraceBound.energyDensity F` in every eligible local lift.
Its continuity, real analyticity and nonnegativity under contraction are
proved. `Chapter20MeanDeficit.meanDeficit` is the literal normalized
Lebesgue integral of this function on the stated Euclidean ball.

The bounded affine chart gives holomorphic extensions of the actual
deficit along complexified real lines. The normalized trace and
Cauchy--Schwarz keep their bounds independent of the target dimension.
`ProjectiveDeficitTaylor.exists_projectiveDeficit_powerSeries_bound`
then supplies an actual real Fréchet power series at each center and,
for each fixed order `k`, a common remainder estimate

\[
 |\delta_f(x+h)-p_{x,<k}(h)|\le A_k\|h\|^k
 \quad(\|h\|\le\rho/8).
\]

The power series and its estimate are obtained from the map; they are
not additional hypotheses of the main lemma.

### A fixed-order route to every strict exponential rate

`PolynomialMeanBound`, `AnalyticTaylorBound` and `PolynomialMeanBall`
prove a norm-equivalence estimate for fixed-degree polynomial functions,
then apply it to actual Taylor partial sums on translated and dilated
closed balls. The measure and its Jacobian are the actual Haar measure
and the actual real source dimension `m = 2*n`. Nonnegativity of the
deficit bounds every small-ball integral by the original large-ball
integral.

For an intermediate rate `0 < c < b`, choose one fixed `k > 0` and
`β > 0` satisfying

\[
 c<b-m\beta,\qquad c<k\beta.
\]

On small balls of radius `r_Q = exp(-βQ)`, the proved interpolation
bound has the form

\[
 \delta_f(x)\le D_{n,k}
 \left((10\sqrt n)^m Q^{2m}e^{-(b-m\beta)Q}
       +A_k e^{-k\beta Q}\right).
\]

Both rates exceed `c`, so the actual exponential limits absorb the
fixed constants and polynomial factor. This is
`Chapter20MeanDeficit.exists_uniform_dimension_threshold`: the deficit
is at most `exp(-cQ)` on the ball of radius `5*sqrt(n)*Q²`, uniformly in
the map and target dimension. Its polydisk corollary covers the closed
coordinate polydisk of radius `3Q²`. All constants, the fixed order,
and the dimension threshold are selected before the map.

This argument uses no growth estimate in `k` for the polynomial
norm-equivalence constant. It proves exactly the strict-rate assertion
needed for the main lemma. The stronger exact-`b` assertion requires an
additional estimate, described below.

### A constructed initial analytic homogeneous lift

`GlobalProjectiveLift.exists_analytic_lift_on_euclideanClosedPolydisk`
constructs an analytic nonzero homogeneous representative near any
prescribed closed coordinate polydisk, from actual local
holomorphicity and contractivity. Its target may be any
finite-dimensional complex inner-product space.

First, `FiniteDimensionalHolomorphic` proves that the original
multivariate `DifferentiableOn ℂ` definition implies `AnalyticOnNhd ℂ`
on an open set. The proof uses the literal polydisk Cauchy projection,
its reproduction identity and a convergent power-series construction.
Consequently the intrinsic projector is actually real smooth; extra
smoothness is not imposed on the original projective map.

For a sufficiently large integer `N`, `SmoothProjectiveFrame` uses the
finite radial product

\[
 S(z)=P(f(z))P(f((N-1)z/N))\cdots P(f(z/N))v_0,
 \qquad 0\ne v_0\in f(0).
\]

Adjacent projectors differ in operator norm by less than one on the
prescribed closed ball. A projector that close to one fixing a nonzero
vector cannot kill that vector. Induction proves nonvanishing and
membership in the required line, while the finite product preserves
smoothness. This supplies the frame by an explicit construction; no
parallel-transport or bundle-triviality theorem is assumed.

`DolbeaultDerivative` defines the actual directional operator from the
real Fréchet derivative,

\[
 \bar\partial_uS(x)=\tfrac12\bigl(D_{\mathbb R}S(x)[u]
       +iD_{\mathbb R}S(x)[iu]\bigr).
\]

`DolbeaultFrameForm` constructs

\[
 \alpha_S(x;u)=
 \frac{\langle S(x),\bar\partial_uS(x)\rangle}{\|S(x)\|^2}.
\]

A normalized local holomorphic representative gives `S = c F` with
actual smooth nonzero scalar `c`. Product rules yield
`bar∂ S = α_S S` and `α_S = c⁻¹ bar∂ c`; actual Hessian symmetry proves
that this scalar form is closed.

`CauchyGreenKernel`, `CauchyGreenRegularity`, `CauchyGreenFTC`,
`CauchyGreenInverse` and `CauchyGreenParameter` prove the literal
one-coordinate solution operator, its real smoothness, its actual
right-inverse identity, and commutation with other parameters. The
nonsingular radial representation is differentiated under compact
interval integrals and evaluated by the fundamental theorem of
calculus. `DolbeaultCoordinatePrimitive` applies that operator on
nested mixed-radius polydisks. `DolbeaultFiniteElimination` uses
closedness to preserve previously vanishing components, giving the
actual solution in `DolbeaultPolydisk.exists_potential`.

Multiplication by `exp(-u)` removes the actual antiholomorphic
derivative. The basis form of the Cauchy--Riemann converse proves
complex differentiability, and the established analyticity theorem
gives the final analytic lift. Coordinate transport is performed after
the frame construction in the original Euclidean norm; it does not
assume that changing to the coordinate supremum norm preserves metric
contractivity.

### Assembly and the exact-rate boundary

The main theorem chooses `c = (a+b)/2`. The original mean bound gives
pointwise deficit at most `exp(-cQ)` on the required closed polydisk.
The initial analytic lift is constructed there and inherits the actual
metric and deficit bounds by projective invariance. The earlier
pointwise gauge yields

\[
 |\log\|G(z)\|^2-\pi\|z\|^2|
 \le16\pi n^2(2^n-1)Q^4e^{-cQ}\le e^{-aQ}
\]

for all sufficiently large `d`. Taking the maximum of the two uniform
thresholds completes the main conclusion from the original hypotheses.

### A degree-dependent estimate for the exact rate in 20.3

The fixed-order argument above loses a small amount of exponential rate.
The new proof lets the order grow. The following steps are formalized
for the actual integrals and the actual projective map.

1. `IntegralEvaluationPoint` chooses a basis maximizing the absolute
   determinant among tuples with each vector in the unit $L^1$ ball.
   Replacing one basis vector bounds each coordinate of $p$ by $\|p\|_1$.
   Averaging the sum of the absolute values of the basis functions then
   gives one point $x$ with
   $|p(x)|\le(\dim V/\mu(K))\int_K |p|$ for every $p$ in the subspace $V$.
2. `PolynomialEvaluationPoint` bounds the dimension for degree at most
   $k-1$ by $k^m$ in real dimension $m$. `PolynomialCenterBound`
   applies the common point estimate to $q(y)=p((y-x)/2)$ on the unit
   ball. This sends $x$ to the center, with the smaller ball contained
   in the unit ball. The Haar change of variables costs $2^m$. Thus
   a Taylor sum of order $k$ has center value bounded in absolute
   value by $(2k)^m$ times the mean of its absolute value.
3. `ExactMeanBall.largeBall_mean_remainder_bound` uses the convenient
   upper bound $(2(k+1))^m$ for the same factor and controls the
   Taylor remainder on a fixed small ball. For $0<b\le B$,
   `Chapter20ExactDeficit` takes $k=\lceil BQ/\log 2\rceil$.
   At the fixed radius the remainder decays as $2^{-k}\le e^{-bQ}$.
   The dimension factor contributes $Q^{2n}$ and the ratio of volumes
   contributes $Q^{4n}$. The resulting pointwise deficit bound is
   $C_{n,B} Q^{6n}e^{-bQ}$ throughout the inner half-ball.
4. `Chapter20ExactLift.lemma_20_3_exact` constructs the initial lift
   and applies the pointwise gauge, costing another $Q^4$. The final
   bound $C'_{n,B} Q^{6n+4}e^{-bQ}$ holds for **every** $d\ge1$,
   uniformly for $0<b\le B$. For fixed $0<a<b$, `lemma_20_3` gives
   one lift whose error is bounded by the minimum of this estimate and
   $e^{-aQ}$ once $d$ is sufficiently large.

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
all these maps. The present formalization instead constructs the needed
analytic lift near the finite closed polydisk and the Gaussian-normalized
lift on its smaller ball directly from the actual projective map.
Both constructions are available in the formal proof of 20.5.

For an admissible test `a`, put

\[
 \mu(a)=\left(\frac{a(0)}{\widehat a(0)}\right)^{1/n},\quad
 B(a)=\frac\pi2\mu(a),\quad Q=d^{1/n}.
\]

### Lemma 20.4 on a finite rectangle

The input is a holomorphic nonvanishing vector $G$ on $B_{Q^2}$ with
log-norm error at most $P e^{-A}$ for some $P\ge0$. The explicit theorem
applies for $Q\ge4$ and $0<8A\le Q^2$. It implies the manuscript statement
when $P=CQ^C$ and $A/Q$ is bounded above. No positive lower bound on
$A/Q$ enters the proof.

Set $r=\|z-w\|$, $T=Q^2/2$ and $H=\sqrt{2A/\pi}/2$. For $r\le 2H$
the affine complex line reaches $z$ and $w$ at the conjugate points
$\pm ir/2$. The reflected Hermitian pairing is holomorphic as a function
of the line parameter. For the error $F$ of that pairing relative to the
polarized Gaussian, the bounds when $P e^{-A}\le1$ are $K e^{-A}$ on
the base and $K e^A$ throughout the rectangle, with $K=(e+1)(1+P)$.
`RectangleMaximum.axis_bound` applies the maximum-modulus principle
to $F e^{-L}$ using

$$
 L(t)=-A-\frac{2Ai}{H}t+\frac{2A}{T^2}(t^2+H^2).
$$

The quadratic term has nonnegative real part on the rectangle. Its
real part is at least $2A$ on the vertical sides and at most one on
the imaginary axis because $2AH^2\le T^2$. Normalizing by the lengths
of the two vectors and completing the square yields, with $D=e^2 K$,

$$
 \sqrt{\operatorname{Tr}(P_z P_w)}\le
 (1+D e^{-A})e^{-\pi r^2/2}
 +D\exp\!\left(-\left(\sqrt A-\sqrt{\pi/2}\,r\right)^2\right).
$$

For $P e^{-A}>1$ the second term alone dominates one. Here $P_z$ denotes
the normalized rank-one projector and $P$ in the coefficient denotes
the scalar input prefactor. The same statement covers $z=w$.

### Theorem 20.5 and the explicit correction

`Chapter20FourierTransfer.theorem_20_5` takes a Schwartz map on
$\mathbb C^n$ represented by complex values with zero imaginary part.
It requires a nonnegative Fourier transform, a positive value of the
transform at zero and nonpositive spatial values at distance at least
one. No additional symmetry assumption is needed. Set

$$
 M=1+\sqrt{4(B+1)(7n+8)},\qquad
 A=BQ+M\sqrt{Q\log Q},\qquad R^2=2(BQ+1)/\pi .
$$

For all sufficiently large $d$, the same $A$ gives both

$$
 -\log(1-\rho_{n,d})\le A,\qquad
 \fint_{B_{10\sqrt n\,Q^2}(c)}(1-e_f)>e^{-A}
$$

for every eligible map $f$ and every center $c$. The threshold may
depend on the test and source dimension. The proof has four steps.

1. `ProjectiveTranslation.translate_mean` preserves contractivity and
   identifies the translated integral. Under the contrary assumption
   the exact-rate lift applies with $b=A/Q\le B+1$.
2. `FourierSeparation.eventually_overlap` uses the polynomial order
   $k=6n+4$. Throughout $r\le R$ the penalty in 20.4 is at least
   $(k+n+4)\log Q$. This yields the actual projector overlap bound
   $e^{-\pi r^2}+Q^{-n-3}$ on $B_{Q^2/4}$.
3. `BallFourierBridge` applies the integral comparison above.
   `FourierMargin.eventually_margin` proves the strict reverse
   inequality at this radius. The scalar gain is at least $a(0)/(BQ)$.
   Multiplication by $Q$ sends both the first-moment boundary error and
   the integrated overlap error to zero. This contradiction establishes
   the local claim.
4. `ProjectiveCapacity.capacity_le_of_local` uses the uniform translated
   ball averaging theorem before taking the limsup and the supremum
   over maps. It yields a positive capacity gap and the logarithmic bound.

### All positive target dimensions and the sharp-rate reduction

Composing a local lift with a complex linear isometric embedding preserves
the directional metric and the energy. `CapacityMonotone.capacity_mono`
therefore proves that capacity is nondecreasing in the target dimension.
The elementary Gaussian test and monotonicity imply $\rho_{n,d}<1$ for
every $n,d\ge1$. The one-coordinate target has capacity zero.

`Chapter20CapacityBounds.fourier_bound_all_dimensions` absorbs the finitely
many small dimensions into a possibly larger correction coefficient. It
keeps the same leading term $BQ$. This extension concerns the global
capacity. The local mean bound uses the original threshold.

`Chapter20FourierTransfer.rate_le_exponent` gives a normalized limsup at
most $B$. For $q=\lfloor Q\rfloor$, `SharpRateReduction.liminf_of_lattice_bound`
shows that an eventual estimate $1-\rho_{n,d}\le C q e^{-Bq}$ implies
a liminf at least $B$. With a matching test,
`SharpRateReduction.limit_of_lattice_bound` proves convergence. The lattice hypotheses of this reduction are now discharged in the three special dimensions. The sharp Fourier tests remain explicit inputs.

## Complete numbered-result map

The following 47 entries use the v4.15 source positions. Entries without a completion mark still require proof of at least one assertion.

| Result | Source label | Location | Full mathematical target |
|---|---|---|---|
| 20.1 | `thm:exactpack32` | R:89 | **Partial.** All three lower bounds are proved. Sharp Fourier witnesses remain for the exact energy-gap exponents `pi/sqrt(3)`, `pi`, and `2 pi` in complex dimensions 1, 4, and 12. |
| 20.2 | `thm:rms33` | R:125 | **Complete.** Both estimates through arbitrary target sizes and the normalized asymptotic on perfect powers with the sharp radial Fourier inputs. |
| 20.3 | `lem:lift32` | R:178 | **Complete.** The exact rate with polynomial factor `Q^(6n+4)` is uniform over `0 < b ≤ B` and all positive target dimensions. The same lift satisfies the strict-rate conclusion for sufficiently large dimensions. |
| 20.4 | `lem:strip32` | R:331 | **Complete.** Projector overlap up to a growing separation with an explicit prefactor and only an upper bound on A/Q. |
| 20.5 | `thm:transfer32` | R:415 | **Complete.** An explicit correction coefficient for all sufficiently large dimensions, every map and every center. The global bound extends to all positive target dimensions after enlarging the coefficient. |
| 20.6 | `prop:eight32` | R:506 | **Complete.** General periodic estimate and explicit bases with squared minima 2 and 4. |
| 20.7 | `prop:hex32` | R:603 | **Complete.** Hexagonal theta competitors with both parity constants and an explicit uniform remainder bound. |
| 20.8 | `lem:local33` | R:709 | **Complete.** All three local inputs imply a controlled lift and a pointwise Hilbert–Schmidt error bound. |
| 20.9 | `lem:gauss33` | R:806 | **Complete.** Both exact correlation identities for the actual Bargmann integral, spectral integrability, the sharp total integral estimate, and the explicit contextual window bound. |
| 20.9a | `ext:mass415` | R:889 | **Complete.** Matrix mass identity, both equality cases, the window constant 32^n and a rank refinement. |
| 20.10 | `lem:shell33` | R:950 | **Complete.** The actual radial shell bound and the application to all three inputs of 20.8. |
| 20.11 | `thm:slope33` | R:1036 | **Complete.** The local bound holds on every radius-Q³ ball. The global lower limit has the same sharp slope coefficient. |
| 20.12 | `cor:concentrate33` | R:1131 | **Complete.** Quantitative spectral concentration and the shrinking-band limit, with the Fourier hypotheses of 20.2. |
| 20.13 | `thm:mean33` | R:1175 | **Complete.** First-moment lower bound of order `Q^(3/2-n) exp(-BQ)` on every translated ball and on the capacity gap. |
| 20.14 | `thm:restrict33` | R:1290 | **Complete.** Planar restriction, both lift estimates, and the bound of order `d^(3/4) exp(-Bd)` on every disk and on the capacity gap. |
| 20.15 | `cor:restrict33` | R:1489 | **Complete.** Slicing bound of order `Q^(7/4-n) exp(-BQ)` for every translated ball and the capacity gap. |
| 20.16 | `lem:square34` | R:1551 | **Complete.** Both square function estimates, the fourth moment and the averaged bound for thin-annulus packets. |
| 20.17 | `thm:damp34` | R:1667 | **Complete.** Absolute mean on every disk and the capacity gap. The second conclusion uses the stated sharp planar test. |
| 20.18 | `lem:outer34` | R:1690 | **Complete.** Two-term directional testing on a thin annulus, including the projected correction. |
| 20.19 | `thm:hopfdamp39` | R:1917 | **Complete.** Both estimates in (20.43) for every admissible test and every complex dimension at least two. The same constant works on every ball and for the capacity gap. |
| 20.20 | `cor:moment34` | R:2073 | **Complete under the stated sharp planar test.** Equation (20.45), both least-dimension laws and bounded remainder for the error at and above the quadratic endpoint. |
| 20.21 | `lem:lp32` | R:2159 | **Complete.** The degree-167 polynomials give an admissible radial Schwartz test with $f(0)=1$ and a positive excess below $10^{-100}$. |
| 20.21a | `ext:width415` | R:2255 | **Complete.** The same test has the stated strict integer enclosure and excess below $6.19\cdot10^{-102}$. |
| 20.22 | `cor:meanbrody32` | R:2311 | The approach to full mean dimension for spaces of Brody curves. |
| 20.23 | `thm:thetaopt33` | R:2373 | Optimal periodic prefactor, localization of near minimizers, and the cost of one missing coordinate. |
| 20.24 | `thm:hexexact33` | R:2645 | Eventual uniqueness of the complete hexagonal optimizer. |
| 20.25 | `thm:rmsperiod34` | R:2816 | Simultaneous minimization of peak and variance, with asymptotic expansion and stability. |
| 20.26 | `thm:singular34` | R:2976 | Sharp quadratic constants for one missing coordinate. |
| 20.26a | `ext:shifts415` | R:3145 | Maximizing shifts for both parities, curvature, limiting constants and rigidity. |
| 20.26b | `ext:stability415` | R:3238 | Quantitative quadratic loss away from the optimal limiting shifts. |
| 20.27 | `thm:parity34` | R:3274 | Fixed-degree rank thresholds and the parity obstruction. |
| 20.28 | `thm:plateau34` | R:3529 | Uniform leading constant at positive fractions of lost coordinates. |
| 20.29 | `thm:half34` | R:3641 | Exact half-rank reduction, attainment, strict rank monotonicity, and sparse-rank bounds. |
| 20.30 | `cor:gain34` | R:3852 | Quantitative gain from one additional coordinate. |
| 20.31 | `lem:compactSol35` | R:4022 | Compactness and linearization at an exponential scale. |
| 20.32 | `thm:goldenSol35` | R:4074 | Two rank thresholds for one application of the monodromy. |
| 20.33 | `cor:returnSol35` | R:4228 | Exact return after three monodromy applications. |
| 20.34 | `thm:gapSol35` | R:4267 | Explicit bounds for excluded ranks and degrees. |
| 20.35 | `thm:exactGold35` | R:4368 | Exact five-class reduction and the optimal second harmonic. |
| 20.36 | `thm:moment36` | R:4568 | Recovery of branch and coefficient from one determinant reading, with sharp range separation. |
| 20.37 | `cor:gain36` | R:4669 | Normalized metric gain inferred from one scalar reading. |
| 20.38 | `thm:robustSol35` | R:4750 | Stability of the thresholds under approximate monodromy. |
| 20.39 | `thm:squareSol35` | R:4868 | Two iterations, seventh roots of unity, and their rank thresholds. |
| 20.40 | `thm:grid35` | R:5153 | Exact theta-density quadrature and the sharp half-rank detection threshold. |
| 20.41 | `thm:back32` | T:13 | Fourier obstruction on compact sources with exponent at most `2 B(a)`. |
| 20.42 | `thm:torus32` | T:136 | Exact connection-preserving readout exponent on polarized tori. |
| 20.43 | `cor:threshold32` | T:214 | Necessary and attainable coordinate thresholds for bounded absolute error. |

## Dependency map

| Results | Essential dependencies |
|---|---|
| 20.1 | 20.3–20.7 give all three lower rates and the conditional limits. Sharp Fourier witnesses in real dimensions 2, 8 and 24 remain open. |
| 20.2 | The lower bound uses 20.11, the slope identity and sharp radial tests. The upper bound uses theta maps, the Gaussian remainder and averaging over translates. All three shell counts are proved. |
| 20.12 | Proved from 20.10, the window estimates of 20.11, the slope identity and a quantitative multiplier bound. |
| 20.3--20.5 | Complete from the original projective and Fourier hypotheses. |
| 20.6--20.7 | Complete, including the reproducing kernel, exact count `q^n`, normalized metric, periodic averaging, special lattices and parity constants. |
| 20.8--20.11 | Proved, including Gaussian localization, the commutator estimate and global averaging. |
| 20.13 | The common lift uses 20.8, 20.9, 20.10 and the window derivatives from 20.11. The patch bounds use polarization from 20.4. The two weighted estimates give the uniform inverse Fourier bound. Pairing with the localized trace and averaging give both conclusions. |
| 20.14 | The centered first-moment witness, planar Fourier restriction, the shifted correlation identity and the integrated overlap bound. |
| 20.15 | Planar grid restriction, affine slicing, Gaussian window estimates and the common first-moment lift. |
| 20.16 | The Gaussian correlation identity, the patch estimate, angular packet geometry and Plancherel for products. |
| 20.17--20.20 | Directional damping and Lp estimates using the packet moments. Theorem 20.17 uses Lemma 20.18. |
| 20.21 and 20.21a | Explicit rational polynomial certificates, Gaussian--Laguerre Fourier transformation, Schwartz regularity, scaling, and rigorous bounds for pi. |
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

## Rational interpolation in 20.21 and 20.21a

[Chapter20Certificate.realization](../SedenionicHopf/Chapter20Certificate.lean)
proves the two results on pp. 295–296 of the integrated edition 4.17 for a
single function. Its statement includes the two exact degrees, the primal
and Fourier formulas, admissibility, normalization and both tolerances.
It requires no sharp Fourier hypothesis.

### What Lean proves

1. [LaguerreParity](../SedenionicHopf/LaguerreParity.lean) proves the
   finite binomial inversion, reconstruction of a polynomial, and the
   sign change of the Laguerre coefficients under the two parity
   conditions. The parameter 168 counts monomials through degree 167.
2. [LaguerrePhysical](../SedenionicHopf/LaguerrePhysical.lean) realizes
   Gaussian moments as Schwartz functions and differentiates their
   Fourier integrals. [LaguerreSlope](../SedenionicHopf/LaguerreSlope.lean)
   proves the recurrence for the transformed moments. In real dimension
   two, [LaguerreSpectrum.laguerre](../SedenionicHopf/LaguerreSpectrum.lean)
   gives the scaled Fourier pair at every positive Gaussian parameter.
   This proof uses finite sums and differentiation under the integral.
3. [LaguerreTest.pair](../SedenionicHopf/LaguerreTest.lean) sets the
   Gaussian parameter to $a/2$ and divides by $P(0)$.
   [RationalSign](../SedenionicHopf/RationalSign.lean) transfers the
   coefficient signs to the two half-lines. [RationalNodes.certificate](../SedenionicHopf/RationalNodes.lean)
   proves radiality, normalization, nonnegativity of the Fourier
   transform and the identity $B(f)=G(0)/(4BH(0))$ under the finite
   conditions.
4. [PiBracket.bounds](../SedenionicHopf/PiBracket.lean) uses Machin's
   identity, alternating sums with 112 and 113 terms and integer rounding
   at scale $10^{160}$ to enclose $\pi$ in an interval of width $10^{-135}$.
   [RationalWidth](../SedenionicHopf/RationalWidth.lean) checks the
   enclosure for $\sqrt3$ by squaring and converts the comparison into
   two strict inequalities in natural numbers.

For the [explicit numerator and denominator](../SedenionicHopf/RationalDigits.lean),
[RationalCheck.width](../SedenionicHopf/RationalCheck.lean) proves
unconditionally

$$
61898611961983657065640 < 10^{124}(\tau-\pi/\sqrt3)
< 61898611961983657065641.
$$

The strict upper tolerances $6.19\cdot10^{-102}$ and $10^{-100}$ follow.
The comparisons use `decide +kernel`. No external arithmetic result is
an axiom of this proof.

### How the kernel checks the witness

1. [CertPoly](../SedenionicHopf/CertPoly.lean) interprets integer lists
   as real polynomials in ascending order. [CertNodes](../SedenionicHopf/CertNodes.lean)
   proves that the list product is multiplication by $R$, with one simple
   and 41 double factors. The unscaled lists have lengths 84 and 85.
2. [CertParity](../SedenionicHopf/CertParity.lean) proves that the integer
   dot products compute the required Laguerre coefficients up to sign.
   The checks cover all 84 odd indices of $RS$ and all 84 even indices
   of $RT$ below 168, including the automatic zero at index 167 for $RS$.
3. [CertMix](../SedenionicHopf/CertMix.lean) forms the scaled sum $G=S+T$
   and difference $S-T$. [CertDivide](../SedenionicHopf/CertDivide.lean)
   checks $S-T=(A-BX)H$ by multiplying back. It proves positivity of all
   84 coefficients of $H$ and the cross product
   $G(0)\,\mathrm{den}=4BH(0)\,\mathrm{num}$.
4. [CertShift](../SedenionicHopf/CertShift.lean) proves that the integer
   Horner shift represents $B^{84}G(A/B+X)$. [CertPositive](../SedenionicHopf/CertPositive.lean)
   verifies all 85 signs. Intermediate lists proposed by `eval%` have
   independent equality proofs by `decide +kernel`.
5. [CertWitness.witness](../SedenionicHopf/CertWitness.lean) supplies the
   finite data to [Chapter20Rational](../SedenionicHopf/Chapter20Rational.lean).
   [CertDegree.degrees](../SedenionicHopf/CertDegree.lean) proves the
   degree of each product. The division identity and shifted positivity
   give $S(A/B)=T(A/B)>0$. The test uses these polynomials and its
   origin ratio equals the stored fraction.

The [independent computation](../scripts/rational_width/width.cpp)
enumerates the shells, checks the ranks modulo $10^9+7$ and reconstructs
the vectors. The Lean proof verifies the candidate data directly and
requires no uniqueness or rank hypothesis. The [reproduction script](../scripts/rational_width/generate.py)
with `--vectors` compares both vectors, both scale factors and the fraction
byte for byte against the four Lean files. The [recorded run](../verification/2026-12-12-polynomial-witness/arithmetic.txt)
reports a 196,322-digit numerator and a 196,321-digit denominator.

`Chapter20Certificate.planar_interval` bounds the liminf and limsup of
the capacity rate. `Chapter20Certificate.moments` gives a lower estimate
for every normalized moment with exponent $\tau$. The positive excess
contributes $\delta d$ to the exponent, so the sharp test in 20.1
remains an independent requirement.

### Earlier independent calculation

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
now implemented as a concrete Schwartz witness. This unnumbered result
is separate from the numbered-result count.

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

The qualitative exact-flat obstruction and the full chain from 20.3 to 20.5 are proved. The remaining inputs for the limits in 20.1 are matching Fourier tests. The compactness argument for attainment of the optimal centered average also remains open.

The optimizer results in 20.23--20.40 still require the general Weyl expansions and the stated rank or modulus optimizations. The elliptic theta sections and their scalar diagonal expansion from 20.7 are available. The planar argument in 20.17 now uses the fourth moment in 20.16 and the directional estimate in 20.18. The higher-dimensional first moment in 20.19 is proved. The moment bounds and inverse laws in 20.20 are proved under the sharp planar Fourier test. The rational test in 20.21 and 20.21a gives an unconditional interval for the planar exponent. The compact-source
results 20.41--20.43 retain the Chapter 19 dependencies listed above,
including the polarized kernel, frame freezing, connection restoration,
and dimension law. The elementary certificate and finite-radius
inequality do not remove these obligations.

The mathematical review found no contradiction in the selected
20.3--20.5 mechanism or the 20.21 construction. The remaining unformalized
arguments have not all been independently validated. Completion claims
continue to refer to precise Lean declarations and their verified
mathematical domains.
