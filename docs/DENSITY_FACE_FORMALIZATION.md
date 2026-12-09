# Density-face formalization for manuscript v4.13

## Mathematical target

The implementation completes the face geometry and affine-dimension part of
Theorem 6.2 (`thm:face`) and the compatible-state assertion of Corollary 6.3
(`cor:twoquantum`). The target is a real unit source `s : State`, with
`IsUnitSource s`. The unknown state is an arbitrary element of
`CMat = Matrix (Fin 16) (Fin 16) ℂ`, required only to be positive semidefinite
and have trace one. There is no purity or reality assumption on that matrix.

`DensityExposed.compatibleStates s` uses the literal 27 coordinate
expectation equations. Its affine dimension is

```lean
Module.finrank ℝ (affineSpan ℝ (compatibleStates s)).direction
```

in the full ambient matrix space. For each marked pair,
`selectedCompatibleStates` uses the corresponding 18 equations and is
proved equal to the full-triple set. Theorems `two_block_eq_compatible` and
`two_block_face_and_finrank` quantify over any distinct labels `i j : Fin 3`.

The legacy coordinate and observable formulas agree with the formulas needed
for this result in v4.13. The code orders source coordinates as
`(α, β, u₁, …, u₇, v₁, …, v₇)`, a fixed permutation of the paper's order.
Its real-valued `expect` is the real part of the trace. The theorem
`compatibleStates_iff_complex_trace` proves that its constraints are exactly
the paper's complex trace equations: the state and every observable are
Hermitian, and `trace_mul_eq_ofReal_expect` proves their product has real trace.

## Implementation map

All modules below are under `SedenionicHopf/`.

| Module | Main declarations and role |
|---|---|
| `DensityGeometry` | `hermitian_finrank`, `density_direction`, `matrix_density_finrank`: compute the actual density-set affine dimension `k² - 1`. |
| `KernelEmbedding` | `columnMatrix_gram`, `columnMatrix_range`: construct orthonormal columns spanning a complex coordinate subspace. |
| `DensityCompression` | `density_image`, `expand_injective`, `affineSpan_finrank_image`: parametrize supported densities and preserve affine dimension. |
| `SupportedDensity` | `DensityCompression.supported_density_finrank`: obtain the dimension for an arbitrary nonzero support. |
| `DensityExposed` | `compatibleStates_isExposed`, `compatibleStates_convex`, `compatibleStates_isExtreme`: establish the face assertions. |
| `DensityFaceDimensions` | `compatible_eq_supported`, `compatible_finrank`, the three stratum theorems, `compatible_face_and_finrank`, `two_block_face_and_finrank`: apply the construction to the finite measurement sets. |

## Proof structure

Real and imaginary self-adjoint parts split all complex matrices into two
real copies of the Hermitian matrices, proving Hermitian dimension `k²`.
The real trace is a nonzero linear functional for `k > 0`, so its kernel
has dimension `k² - 1`.

For traceless Hermitian `H`, the Gram matrices `(I + H)ᴴ * (I + H)` and
`(I - H)ᴴ * (I - H)` have the same strictly positive trace
`c = k + trace(Hᴴ * H)`. Normalization gives density matrices `D₊, D₋`
with `H = (c / 4) • (D₊ - D₋)`. Thus every traceless Hermitian direction
belongs to the actual affine hull; the reverse inclusion follows from
trace one. The result is transported to the full matrix space.

A support `K` is transported from its raw coordinates to `EuclideanSpace`
to choose an orthonormal basis. Its column matrix `U` satisfies
`Uᴴ * U = I` and has range exactly `K`. Expansion `D ↦ U * D * Uᴴ` and
compression `R ↦ Uᴴ * R * U` are inverse on supported Hermitian matrices
and preserve positivity and trace. Expansion is injective and real-linear,
so mapping the actual affine span transfers the dimension theorem.

The existing finite-observation support theorem identifies the compatible
set with densities supported on `complexKernel (W3 s)`. The continuous real
functional `R ↦ -expect R (complexify (W3 s))` attains its maximum zero
exactly there. This proves `IsExposed`; convexity of all densities then gives
`Convex` and `IsExtreme`.

| Source stratum | Complex kernel dimension | Real affine dimension |
|---|---:|---:|
| `0 < A s` | 1 | 0 |
| `A s = 0`, `Vec7.cross s.u s.v ≠ Vec7.zero` | 6 | 35 |
| `A s = 0`, `Vec7.cross s.u s.v = Vec7.zero` | 7 | 48 |

Here `A s = s.a² + s.b²`. The regular compatible set is also identified
with the singleton source projection by `compatible_eq_singleton_regular`.

## Validation and boundaries

With the pinned toolchain and dependency manifest:

```sh
lake build SedenionicHopf.DensityFaceDimensions
lake env lean AuditDensityGeometry.lean > AuditDensityGeometry.lean.log
python3 scripts/check_axioms.py --source AuditDensityGeometry.lean AuditDensityGeometry.lean.log
lake env lean AuditDensityDimensions.lean > AuditDensityDimensions.lean.log
python3 scripts/check_axioms.py --source AuditDensityDimensions.lean AuditDensityDimensions.lean.log
```

The audits name every public theorem in these six modules. The permitted
axioms are the standard `propext`, `Classical.choice`, and `Quot.sound`;
the implementation introduces no admitted proofs or custom axioms.

This addition does not formalize the whole manuscript, including Theorems
10.1, 13.4, or 15.1. The differential-rank assertion in Corollary 6.3 belongs
to the existing derivative and rank modules. Pair equality here concerns
ideal data of a real unit target; it does not assert completion of arbitrary
mixed-state measurement data.
