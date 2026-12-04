# Next obligation: affine dimensions of the density faces

**Status: implementation plan, not an audited Lean result.** The current
kernel dimensions and support theorems do not yet include a formal affine
dimension calculation. This note records a route for the remaining dimensions
0, 35, and 48 without assuming a spectral formula or a relative-interior result.

## Generic density matrices

Let `H_k` be the real vector space of Hermitian complex `k × k` matrices,
and `D_k` its positive-semidefinite trace-one subset, with `k > 0`.

The self-adjoint real and imaginary parts give a real linear equivalence

\[
M_k(\mathbb C)\simeq_{\mathbb R} H_k\times H_k.
\]

Combine `Module.finrank_matrix`, `Module.finrank_prod`, and
`Complex.basisOneI` to derive `finrank ℝ H_k = k²`. The nonzero real trace
functional then has a kernel of dimension `k² - 1`, using
`Module.Dual.finrank_ker_add_one_of_ne_zero`.

The needed self-adjoint decomposition APIs are in the pinned
[Complex module](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Complex/Module.lean):
`realPart`, `imaginaryPart`, `realPart_add_I_smul_imaginaryPart`,
`realPart_I_smul`, and `imaginaryPart_I_smul`. Their names are at the root
namespace. A new bundled `LinearEquiv` and trace functional are still needed.

## An algebraic proof of the affine span

For a traceless Hermitian matrix `H`, put

\[
A_\pm=(I\pm H)^*(I\pm H)=(I\pm H)^2,\qquad
c=k+\operatorname{tr}(H^2).
\]

Both `A_±` are positive semidefinite, their traces equal `c`, and `c > 0`.
For `D_± = A_± / c`, both matrices belong to `D_k`, while

\[
H=\frac c4(D_+-D_-).
\]

Thus every traceless Hermitian direction belongs to the direction of the
affine span of `D_k`. Conversely, every difference of two density matrices
has trace zero. Together with the density `I/k`, this identifies the affine
span with the trace-one hyperplane and its direction with the trace kernel.

Existing ingredients include `Matrix.posSemidef_conjTranspose_mul_self`,
`Matrix.trace_add`, `Matrix.trace_sub`, `Matrix.trace_smul`,
`Matrix.trace_one`, `AffineSubspace.vsub_mem_direction`, and
`AffineSubspace.direction_mk'`. The repository's
`QuantumSupport.gram_trace_re` is already generic in the finite index type
and gives the nonnegativity of `tr(H²)` for Hermitian `H`.
The normalization and affine-span arguments still require new proofs.

## Transport to a supported face

For a complex subspace `K` of dimension `k`, choose a matrix `U` with
orthonormal columns spanning `K`. With `Uᴴ U = I`, the maps

\[
D\longmapsto UDU^*,\qquad R\longmapsto U^*RU
\]

are inverse between Hermitian `k × k` matrices and ambient Hermitian matrices
supported on `K`. They preserve positivity and trace. The supported inverse
identity uses `P R = R` for `P = U Uᴴ`; Hermitian symmetry also gives `R P = R`.

Useful existing APIs include `stdOrthonormalBasis`,
`OrthonormalBasis.reindex`, `Matrix.PosSemidef.conjTranspose_mul_mul_same`,
`Matrix.PosSemidef.mul_mul_conjTranspose_same`, and the rectangular-matrix
version of `Matrix.trace_mul_comm`. Affine-span transport uses
`AffineSubspace.map_span` and `AffineSubspace.map_direction`.

The ambient `WitnessKernels.C16` is a raw Pi space. Transport its algebraic
kernel to `EuclideanSpace ℂ (Fin 16)` before using orthonormal-basis APIs;
`WithLp.linearEquiv 2 ℂ (Fin 16 → ℂ)` supplies the linear equivalence.
A compression equivalence, its preservation properties, and its application
to the concrete witness kernels are all still required.

Once these results are proved and audited, substituting the established
kernel dimensions `k = 1, 6, 7` will give the real affine dimensions
`0, 35, 48`. No such substitution is currently counted as a Lean affine
dimension theorem.
