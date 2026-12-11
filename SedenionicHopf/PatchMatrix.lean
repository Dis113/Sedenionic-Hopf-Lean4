import SedenionicHopf.PatchVectors

/-!
# The matrix and the overlap of the weighted vectors
-/

namespace SedenionicHopf.PatchMatrix

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchVectors
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

theorem vector_eq (T S : ℝ) (G : Source n → Source d) (x : Source n) :
    vector T S G x = Real.exp (-π * (1 + (S ^ 2)⁻¹) * ‖x‖ ^ 2 / 2) • extension T G x := by
  rw [vector, damp, raw, smul_smul, ← Real.exp_add]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem matrix_eq (T S : ℝ) (G : Source n → Source d) (x : Source n) :
    matrixField (1 + (S ^ 2)⁻¹) (field T G) x = ProjectiveProjector.outer (vector T S G x) := by
  let a := -π * (1 + (S ^ 2)⁻¹) * ‖x‖ ^ 2
  have ha : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [vector_eq]
  ext i j : 1
  change Real.exp a • (field T G x i * conj (field T G x j)) =
    (Real.exp (a / 2) • extension T G x) i * conj ((Real.exp (a / 2) • extension T G x) j)
  rw [ha]
  simp only [PiLp.smul_apply, Complex.real_smul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  change _ = (Real.exp (a / 2) : ℂ) * field T G x i *
    ((Real.exp (a / 2) : ℂ) * conj (field T G x j))
  ring

theorem overlap_eq (T S : ℝ) (G : Source n → Source d) (x y : Source n) :
    traceOverlap (1 + (S ^ 2)⁻¹) (field T G) x y =
      ‖⟪vector T S G x, vector T S G y⟫_ℂ‖ ^ 2 := by
  have he (v w : Source d) : ProjectiveProjector.hermitianProduct v w = ⟪v,w⟫_ℂ := by
    simp [ProjectiveProjector.hermitianProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [traceOverlap, matrix_eq, matrix_eq, ProjectiveProjector.trace_outer_mul_outer,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, he]

/-- Interpret the paper's matrix as an operator on the Euclidean target. -/
def operator (lam : ℝ) (F : Source n → Fin d → ℂ) (x : Source n) : Source d →L[ℂ] Source d :=
  (Matrix.toEuclideanLin (matrixField lam F x)).toContinuousLinearMap

theorem operator_eq (T S : ℝ) (G : Source n → Source d) (x : Source n) :
    operator (1 + (S ^ 2)⁻¹) (field T G) x =
      (innerSL ℂ (vector T S G x)).smulRight (vector T S G x) := by
  rw [operator, matrix_eq]
  let u := vector T S G x
  apply ContinuousLinearMap.ext
  intro v
  ext i : 1
  change (∑ j, u i * conj (u j) * v j) = ⟪u, v⟫_ℂ * u i
  simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end SedenionicHopf.PatchMatrix
