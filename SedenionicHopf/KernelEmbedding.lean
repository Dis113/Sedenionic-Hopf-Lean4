import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Orthonormal columns for a complex coordinate subspace

The witness kernels are subspaces of a raw function space.  This module
transports such a subspace to Euclidean space, chooses an orthonormal basis,
and returns it as a rectangular matrix in the original coordinates.
It supplies the change of coordinates needed to identify a supported
density face with density matrices of the kernel dimension.
-/

namespace SedenionicHopf.KernelEmbedding

open Matrix
open scoped Matrix BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {n : Type*} [Fintype n]

/-- The given coordinate subspace, equipped with its Euclidean inner product. -/
def euclideanSubspace (K : Submodule ℂ (n → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  K.comap (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap

/-- Changing the ambient norm does not change the underlying complex subspace. -/
def euclideanSubspaceEquiv (K : Submodule ℂ (n → ℂ)) :
    euclideanSubspace K ≃ₗ[ℂ] K where
  toFun x := ⟨(WithLp.linearEquiv 2 ℂ (n → ℂ)) x.1, x.2⟩
  invFun x := ⟨(WithLp.linearEquiv 2 ℂ (n → ℂ)).symm x.1, by
    change (WithLp.linearEquiv 2 ℂ (n → ℂ))
      ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm x.1) ∈ K
    rw [LinearEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact (WithLp.linearEquiv 2 ℂ (n → ℂ)).apply_symm_apply x.1
  map_add' x y := by
    apply Subtype.ext
    exact (WithLp.linearEquiv 2 ℂ (n → ℂ)).map_add x.1 y.1
  map_smul' a x := by
    apply Subtype.ext
    exact (WithLp.linearEquiv 2 ℂ (n → ℂ)).map_smul a x.1

theorem euclideanSubspace_finrank (K : Submodule ℂ (n → ℂ)) :
    Module.finrank ℂ (euclideanSubspace K) = Module.finrank ℂ K :=
  LinearEquiv.finrank_eq (euclideanSubspaceEquiv K)

/-- An orthonormal basis indexed by the original algebraic dimension. -/
def kernelBasis (K : Submodule ℂ (n → ℂ)) :
    OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ (euclideanSubspace K) :=
  (stdOrthonormalBasis ℂ (euclideanSubspace K)).reindex
    (finCongr (euclideanSubspace_finrank K))

/-- The basis vectors as columns in the original raw coordinate space. -/
def columnMatrix (K : Submodule ℂ (n → ℂ)) :
    Matrix n (Fin (Module.finrank ℂ K)) ℂ :=
  fun i j => (WithLp.linearEquiv 2 ℂ (n → ℂ)) (kernelBasis K j).1 i

theorem columnMatrix_gram (K : Submodule ℂ (n → ℂ)) :
    (columnMatrix K)ᴴ * columnMatrix K = 1 := by
  ext i j
  have h := (orthonormal_iff_ite.mp (kernelBasis K).orthonormal) i j
  change ⟪(kernelBasis K i).1, (kernelBasis K j).1⟫_ℂ =
    (if i = j then (1 : ℂ) else 0) at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    columnMatrix, dotProduct, Pi.star_apply, mul_comm] using h

theorem columnMatrix_range (K : Submodule ℂ (n → ℂ)) :
    LinearMap.range (columnMatrix K).mulVecLin = K := by
  apply le_antisymm
  · rintro x ⟨c, rfl⟩
    have hcol (j : Fin (Module.finrank ℂ K)) :
        (fun i => columnMatrix K i j) ∈ K := (kernelBasis K j).2
    have hsum : (∑ j, c j • (fun i => columnMatrix K i j)) ∈ K :=
      K.sum_mem fun j _ => K.smul_mem (c j) (hcol j)
    have he : columnMatrix K *ᵥ c = ∑ j, c j • (fun i => columnMatrix K i j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [Matrix.mulVecLin_apply, he]
    exact hsum
  · intro x hx
    let y : euclideanSubspace K := (euclideanSubspaceEquiv K).symm ⟨x, hx⟩
    refine ⟨fun j => (kernelBasis K).repr y j, ?_⟩
    have h := congrArg (fun z : euclideanSubspace K =>
      ((euclideanSubspaceEquiv K) z).1) ((kernelBasis K).sum_repr y)
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul] at h
    have hy : ((euclideanSubspaceEquiv K) y).1 = x := by
      simp [y]
    rw [hy] at h
    ext i
    have hi := congrFun h i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, columnMatrix,
      euclideanSubspaceEquiv, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hi

/-- Every finite-dimensional coordinate subspace admits an isometric column matrix. -/
theorem exists_orthonormal_columns (K : Submodule ℂ (n → ℂ)) :
    ∃ U : Matrix n (Fin (Module.finrank ℂ K)) ℂ,
      Uᴴ * U = 1 ∧ LinearMap.range U.mulVecLin = K :=
  ⟨columnMatrix K, columnMatrix_gram K, columnMatrix_range K⟩

end

end SedenionicHopf.KernelEmbedding
