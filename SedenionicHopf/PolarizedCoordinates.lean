import Mathlib.Data.Complex.FiniteDimensional
import SedenionicHopf.Chapter20MeanDeficit
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Real coordinates on a complex Euclidean source

Use all real parts first and then all imaginary parts. In these coordinates
the real volume of a half-open fundamental cell is the absolute determinant.
-/

namespace SedenionicHopf.PolarizedCoordinates

open EuclideanWirtinger MeasureTheory
open scoped InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

private def axis : Fin (n + n) → Source n :=
  Fin.append (fun k : Fin n => EuclideanSpace.single k (1 : ℂ))
    (fun k : Fin n => EuclideanSpace.single k Complex.I)

private theorem inner_re (x y : Source n) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have he : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) x y
  linarith only [he, norm_add_sq_real x y]

private theorem read_re (i : Fin n) (v : Source n) :
    ⟪axis (i.castAdd n), v⟫_ℝ = (v i).re := by
  rw [inner_re, axis, Fin.append_left, EuclideanSpace.inner_single_left,
    map_one, one_mul]

private theorem read_im (i : Fin n) (v : Source n) :
    ⟪axis (i.natAdd n), v⟫_ℝ = (v i).im := by
  rw [inner_re, axis, Fin.append_right, EuclideanSpace.inner_single_left,
    Complex.conj_I]
  simp

private theorem axis_orthonormal : Orthonormal ℝ (axis (n := n)) := by
  rw [orthonormal_iff_ite]
  have ne (i j : Fin n) : i.castAdd n ≠ j.natAdd n := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
    omega
  intro i j
  induction i using Fin.addCases (m := n) (n := n) <;>
    induction j using Fin.addCases (m := n) (n := n)
  · rw [read_re, axis, Fin.append_left]
    simp [EuclideanSpace.single_apply, eq_comm, Fin.ext_iff, apply_ite]
  · rw [read_re, axis, Fin.append_right]
    rw [if_neg (ne _ _)]
    simp [EuclideanSpace.single_apply, apply_ite]
  · rw [read_im, axis, Fin.append_left]
    rw [if_neg (Ne.symm (ne _ _))]
    simp [EuclideanSpace.single_apply, apply_ite]
  · rw [read_im, axis, Fin.append_right]
    simp [EuclideanSpace.single_apply, eq_comm, Fin.ext_iff, apply_ite]

def reference (n : ℕ) [NeZero n] : OrthonormalBasis (Fin (n + n)) ℝ (Source n) :=
  OrthonormalBasis.mk (axis_orthonormal (n := n))
    (axis_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin, Fintype.card_fin, two_mul])).ge

variable [NeZero n]

theorem coordinates_re (v : Fin (n+n) → Source n) (i : Fin n) (j : Fin (n+n)) :
    (reference n).toBasis.toMatrix v (i.castAdd n) j = (v j i).re := by
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, reference, OrthonormalBasis.coe_mk, read_re]

theorem coordinates_im (v : Fin (n+n) → Source n) (i : Fin n) (j : Fin (n+n)) :
    (reference n).toBasis.toMatrix v (i.natAdd n) j = (v j i).im := by
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, reference, OrthonormalBasis.coe_mk, read_im]

/-- Compute the determinant of generators with lower triangular coordinates. -/
theorem det_of_lower (v : Fin (n+n) → Source n) (c : Fin (n+n) → Fin (n+n) → ℝ)
    (hc : ∀ i j, (reference n).toBasis.toMatrix v i j = c i j)
    (ht : ∀ i j, i < j → c i j = 0) {a : ℝ} (hd : ∏ i, c i i = a) :
    (reference n).toBasis.det v = a := by
  have h : ((reference n).toBasis.toMatrix v).BlockTriangular OrderDual.toDual := by
    intro i j hij
    rw [hc, ht i j hij]
  rw [Basis.det_apply, Matrix.det_of_lowerTriangular _ h]
  simp_rw [hc]
  exact hd

theorem cell_volume (b : Basis (Fin (n+n)) ℝ (Source n)) :
    volume.real (ZSpan.fundamentalDomain b) = |(reference n).toBasis.det b| := by
  rw [ZSpan.measureReal_fundamentalDomain b volume (reference n).toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped (reference n).toBasis volume),
    OrthonormalBasis.coe_toBasis, measureReal_def, (reference n).volume_parallelepiped]
  simp

end

end SedenionicHopf.PolarizedCoordinates
