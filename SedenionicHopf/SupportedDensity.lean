import SedenionicHopf.DensityGeometry
import SedenionicHopf.DensityCompression
import SedenionicHopf.KernelEmbedding

/-!
# Affine dimension of density matrices on a complex subspace

This is the generic bridge from the complex dimension of a nonzero support
to the real affine dimension of its full density-matrix set.
-/

namespace SedenionicHopf.DensityCompression

open Matrix Module
open scoped Matrix ComplexOrder

noncomputable section

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Positive trace-one matrices supported on a complex `k`-dimensional
subspace have real affine dimension `k^2 - 1`. -/
theorem supported_density_finrank (K : Submodule ℂ (m → ℂ))
    (hk : 0 < finrank ℂ K) :
    finrank ℝ (affineSpan ℝ (supportedDensitySet K)).direction =
      finrank ℂ K ^ 2 - 1 := by
  letI : Nonempty (Fin (finrank ℂ K)) := ⟨⟨0, hk⟩⟩
  let U := KernelEmbedding.columnMatrix K
  have hU : Uᴴ * U = 1 := KernelEmbedding.columnMatrix_gram K
  have hrange : LinearMap.range U.mulVecLin = K :=
    KernelEmbedding.columnMatrix_range K
  have himage := density_image U hU
  rw [hrange] at himage
  rw [← himage, affineSpan_finrank_image (expand U) (expand_injective U hU)]
  simpa only [DensityGeometry.matrixDensitySet, Fintype.card_fin] using
    DensityGeometry.matrix_density_finrank (n := Fin (finrank ℂ K))

end
end SedenionicHopf.DensityCompression
