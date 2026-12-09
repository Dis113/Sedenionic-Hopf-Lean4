# Fiber topology in manuscript v4.13

This extension completes the topological assertions of **Theorem 3.1** and
combines them with the previously proved ranks of the actual tangent
derivative. It also proves the first assertion of **Corollary 3.2**: the
critical source locus is a thirteen-sphere.

The manuscript source is `Sedenionic_Hopf_Geometry_v4_13.tex`, SHA-256
`56e66912330f19b1aaaa2ee47765f479ae7e26bedc49a60afbde1d75ee1a3044`.
The relevant labels are `thm:fibers` and `cor:critical`.

## The completed classification

For every normalized source `s`, the formal statements give:

| Source condition | Real observation fiber | Rank of the tangent derivative | Fiber modulo sign |
|---|---|---:|---|
| `0 < A s` | The antipodal pair, homeomorphic to `Sphere 0` | 15 | A point, explicitly homeomorphic to `PUnit` |
| `A s = 0`, `z s ≠ Vec7.zero` | Homeomorphic to `Sphere 5` | 10 | Homeomorphic to `RealProjectiveSpace 5` |
| `A s = 0`, `z s = Vec7.zero` | Homeomorphic to `Sphere 6` | 9 | Homeomorphic to `RealProjectiveSpace 6` |

The three assembled declarations are
`FiberProjective.regular_fiber_classification`,
`FiberProjective.noncollinear_fiber_classification`, and
`FiberProjective.collinear_fiber_classification`.
They contain actual `Homeomorph` objects, with both continuity proofs and
inverse laws. The regular case also has the literal antipodal-pair theorem
`regular_fiber_antipodal` and the one-point quotient theorem
`regular_projective_subsingleton`.

The noncollinear statement, for example, has the form:

```lean
theorem noncollinear_fiber_classification
    (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hz : z s ≠ Vec7.zero) :
    Nonempty (fiber s ≃ₜ Sphere 5) ∧
      AnalyticDerivative.rankF s = 10 ∧
      Nonempty (ProjectiveFiber s ≃ₜ
        AntipodalQuotient.RealProjectiveSpace 5)
```

`FiberObservation.z_eq_zero_iff_cross_eq_zero` and its nonzero counterpart
connect the manuscript's axis `z = -2 (u × v)` to the cross-product conditions
of the existing kernel and rank theorems.

## The spaces and topologies are fixed by the original coordinates

The real source space is the existing `JacobianRank.Ambient`, a finite
product of copies of `ℝ` with its standard product topology. The fiber is
the existing set

```lean
{x : Ambient |
  IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x)}
```

with its inherited subspace topology. `SameTriple` compares the actual
three marked blocks `h0`, `h1`, and `h2`. The new theorem
`FiberObservation.fiber_eq_observation_preimage` identifies this set
literally with the normalized level set of
`AnalyticDerivative.observe AnalyticDerivative.marked`.
`continuous_jointObservation` proves that this map is continuous, using
its already established Frechet derivative.

There is a necessary norm distinction. The default norm on a nested
product is the maximum norm, whereas the manuscript's source norm is

\[
\operatorname{sourceSq}(s)=a^2+b^2+\lVert u\rVert_2^2+\lVert v\rVert_2^2.
\]

`FiberTopology.ambientEuclideanEquiv` is an explicit continuous linear
equivalence from the original coordinate product to
`EuclideanSpace ℝ (Fin 16)`. The theorem `ambientEuclidean_norm_sq` proves

```lean
‖ambientEuclideanEquiv x‖ ^ 2 = sourceSq (unpack16 x)
```

before restricting the map to unit sources. Thus the unit-sphere
identification concerns the Euclidean source equation from the paper.

The definition

```lean
Sphere n := Metric.sphere
  (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
```

uses the standard Euclidean sphere and its existing topology.
No topology on the source or fiber is assigned by transporting a chosen
sphere topology.

## Proof construction

The previously verified `WitnessKernels.triple_unit_kernel` identifies the
entire observation fiber with the normalized unit sphere of the real
kernel of the actual witness matrix `W3 s`. The real kernel dimensions are
one, six, and seven in the three strata.

`SubspaceSphere` constructs a homeomorphism from a finite-dimensional real
subspace's unit sphere to the standard Euclidean sphere. It first passes
between the ambient subtype and the intrinsic subspace sphere, then uses
the representation in `stdOrthonormalBasis`. The orthonormal basis is a
classical choice; its representation preserves norms and is continuous in
both directions.

`FiberTopology.unitInHomeomorphSphere` combines this generic construction
with the proved Euclidean coordinate identity. `fiberHomeomorphSphere`
applies it to the actual witness kernel. Instantiating dimensions one,
six, and seven gives `regularFiberHomeomorph`,
`noncollinearFiberHomeomorph`, and `collinearFiberHomeomorph`.

All stages preserve negation. `unpack16_neg` identifies coordinate
negation with the paper's `negState`; the sphere homeomorphisms have
explicit theorems `e (-x) = -e x`.

## Projective fibers

`AntipodalQuotient` uses the equivalence relation

```lean
x = y ∨ x = -y
```

and the standard quotient topology supplied by Mathlib. The canonical
projection is proved continuous and a quotient map. An odd homeomorphism
induces a homeomorphism between these quotients; continuity of both
directions is proved using the quotient-map API.

`RealProjectiveSpace n` is explicitly defined as the standard unit
`n`-sphere modulo this antipodal relation, with that quotient topology.
This is the sphere-quotient model of real projective space. The extension
does not introduce a topology on Mathlib's separate algebraic
`Projectivization` type or require a comparison with that representation.

`ProjectiveFiber s` is the antipodal quotient of the actual observation
fiber. The two critical homeomorphisms descend from the odd sphere
homeomorphisms. For a regular source, the existing algebraic theorem says
every fiber point is the source or its negative; all quotient classes
therefore equal the source class. This supplies an explicit homeomorphism
to the one-point space `PUnit`.

## The critical source locus

`CriticalLocus.criticalLocus` is defined by the actual derivative rank:

```lean
{x : Ambient |
  IsUnitSource (unpack16 x) ∧
    AnalyticDerivative.rankF (unpack16 x) < 15}
```

`rankF_lt_15_iff_A_eq_zero` proves that, on the source sphere, rank loss is
equivalent to `A = 0`. Over the reals this is precisely `a = b = 0`.
The explicit subspace `criticalPlane` is linearly equivalent to `V7 × V7`
and has real dimension fourteen. Its source unit sphere is exactly the
critical locus. `criticalLocusHomeomorph` consequently identifies the
actual critical locus with `Sphere 13` in its inherited topology.

This is the source-locus assertion of Corollary 3.2. The remaining
assertions of that corollary concerning the critical image and normalized
zero divisors are not claimed by this extension.

## Module and declaration map

| Module | Main role |
|---|---|
| `SubspaceSphere` | Generic subspace-sphere homeomorphisms and their compatibility with negation |
| `AntipodalQuotient` | Actual quotient topology, induced homeomorphisms, and the sphere-quotient definition of real projective space |
| `FiberTopology` | Euclidean norm bridge, the literal fibers, and the three odd sphere homeomorphisms |
| `FiberObservation` | Continuous actual observation, equality with its normalized level sets, and the axis-condition bridge |
| `FiberProjective` | Projective fibers, regular one-point quotient, and the three assembled statements of Theorem 3.1 |
| `CriticalLocus` | Exact rank-loss locus, its fourteen-dimensional plane, and the homeomorphism with `Sphere 13` |

`AuditFiberGeometry.lean` audits the constructions as well as their
theorems: the continuous linear equivalence, `Homeomorph` definitions,
quotient setoid, and named instances are included. `AuditFiberClassification.lean`
covers the observation bridges, the assembled classification, the regular
one-point quotient, and the critical-locus construction. The only permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Boundary of the result

The topology of each fiber and the critical source locus are established
here. The topology of the global observation image is a separate problem.
In particular, this extension does not prove the homotopy decomposition
of Section 10, the exact suspension result of Section 13, bundle and
characteristic-class statements, or the Kahler rigidity result of
Section 15. The general spectral orientation reduction is also still
separate from the already verified special-family determinants.

See [VERIFICATION.md](../VERIFICATION.md) for the full verification ledger
and the remaining manuscript obligations.
