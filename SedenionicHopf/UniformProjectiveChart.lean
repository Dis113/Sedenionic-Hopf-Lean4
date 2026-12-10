import SedenionicHopf.ProjectiveHolomorphic
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Intrinsic line projections and dimension-uniform affine charts

The line projection is the actual orthogonal projection onto the one-dimensional
subspace of `Projectivization`.  Its formula in a local lift is used for the
metric differential estimate; no projective distance axiom is introduced.
-/

namespace SedenionicHopf.UniformProjectiveChart

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The actual orthogonal projection onto a projective line, with its original
complex Euclidean operator norm. -/
def lineProjection (p : Projectivization ℂ E) : E →L[ℂ] E :=
  p.submodule.subtypeL.comp p.submodule.orthogonalProjection

/-- The local homogeneous-coordinate formula for the intrinsic projection. -/
theorem lineProjection_mk_apply (v : E) (hv : v ≠ 0) (e : E) :
    lineProjection (Projectivization.mk ℂ v hv) e =
      (@inner ℂ E _ v e / (‖v‖ ^ 2 : ℝ)) • v := by
  change (((ℂ ∙ v).orthogonalProjection e) : E) = _
  exact Submodule.orthogonalProjection_singleton ℂ e

/-- Every projected vector lies in the actual projective subspace. -/
theorem lineProjection_apply_mem (p : Projectivization ℂ E) (v : E) :
    lineProjection p v ∈ p.submodule :=
  (p.submodule.orthogonalProjection v).property

/-- The projection fixes precisely the vectors in its projective line. -/
theorem lineProjection_apply_eq_self_iff (p : Projectivization ℂ E) (v : E) :
    lineProjection p v = v ↔ v ∈ p.submodule :=
  Submodule.orthogonalProjection_eq_self_iff

/-- Every nonzero output of the projection represents the original point. -/
theorem projectivization_lineProjection (p : Projectivization ℂ E) (v : E)
    (h : lineProjection p v ≠ 0) :
    Projectivization.mk ℂ (lineProjection p v) h = p := by
  induction p using Projectivization.ind with
  | h u hu =>
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨@inner ℂ E _ u v / (‖u‖ ^ 2 : ℝ), (lineProjection_mk_apply u hu v).symm⟩

/-- Orthogonal line projections are contractions in the actual target norm. -/
theorem norm_lineProjection_apply_le (p : Projectivization ℂ E) (v : E) :
    ‖lineProjection p v‖ ≤ ‖v‖ := by
  change ‖p.submodule.orthogonalProjection v‖ ≤ ‖v‖
  calc
    ‖p.submodule.orthogonalProjection v‖ ≤ ‖p.submodule.orthogonalProjection‖ * ‖v‖ :=
      p.submodule.orthogonalProjection.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (Submodule.orthogonalProjection_norm_le p.submodule) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- The operator norm of the intrinsic projection is at most one. -/
theorem norm_lineProjection_le (p : Projectivization ℂ E) : ‖lineProjection p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_lineProjection_apply_le p v

/-- The homogeneous formula, extended to the zero vector, as an actual
complex continuous linear operator. -/
def vectorProjection (v : E) : E →L[ℂ] E :=
  ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • (innerSL ℂ v).smulRight v

@[simp]
theorem vectorProjection_apply (v e : E) :
    vectorProjection v e = (@inner ℂ E _ v e / (‖v‖ ^ 2 : ℝ)) • v := by
  simp only [vectorProjection, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply, div_eq_mul_inv, mul_smul]
  exact smul_comm _ _ _

/-- The operator formula agrees with the intrinsic projection on nonzero lifts. -/
theorem lineProjection_mk (v : E) (hv : v ≠ 0) :
    lineProjection (Projectivization.mk ℂ v hv) = vectorProjection v := by
  ext e
  rw [lineProjection_mk_apply, vectorProjection_apply]

end
end SedenionicHopf.UniformProjectiveChart
