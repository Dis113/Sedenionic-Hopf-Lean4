import SedenionicHopf.DolbeaultCalculus
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Antilinearity of the actual Dolbeault directional derivative -/

namespace SedenionicHopf.DolbeaultDerivative

open Complex
open scoped BigOperators ComplexConjugate

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The antiholomorphic derivative, regarded as an actual real continuous
linear map of its direction. -/
def dbarDirection (f : V → E) (x : V) : V →L[ℝ] E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f x + I • (fderiv ℝ f x).comp (I • (1 : V →L[ℝ] V)))

@[simp] theorem dbarDirection_apply (f : V → E) (x u : V) :
    dbarDirection f x u = dbar f x u := rfl

omit [IsScalarTower ℝ ℂ V] in
theorem dbar_I_direction (f : V → E) (x u : V) :
    dbar f x (I • u) = (-I) • dbar f x u := by
  simp only [dbar_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  match_scalars
  all_goals
    ring_nf <;> norm_num [Complex.I_sq]

private theorem complex_smul_decomp (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (I • v) := by
  have hr (r : ℝ) (w : V) : (r : ℂ) • w = r • w :=
    IsScalarTower.algebraMap_smul ℂ r w
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * I) • v := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, hr, hr]

/-- Antilinearity is derived from the actual real derivative. -/
theorem dbar_smul_direction (f : V → E) (x u : V) (c : ℂ) :
    dbar f x (c • u) = conj c • dbar f x u := by
  rw [← dbarDirection_apply, complex_smul_decomp c u, map_add, map_smul, map_smul]
  simp only [dbarDirection_apply, dbar_I_direction]
  rw [complex_smul_decomp (conj c) (dbar f x u)]
  simp [neg_smul, smul_neg]

/-- Vanishing on a complex basis implies vanishing in every direction. -/
theorem dbar_eq_zero_of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    (f : V → E) (x : V) (h : ∀ i, dbar f x (b i) = 0) (u : V) :
    dbar f x u = 0 := by
  rw [← b.sum_repr u, ← dbarDirection_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [dbar_smul_direction, h i]

/-- The basis form of the actual Cauchy--Riemann converse. -/
theorem differentiableAt_of_dbar_basis_eq_zero {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ V) {f : V → E} {x : V} (hf : DifferentiableAt ℝ f x)
    (h : ∀ i, dbar f x (b i) = 0) : DifferentiableAt ℂ f x :=
  differentiableAt_of_dbar_eq_zero hf (dbar_eq_zero_of_basis b f x h)

end
end SedenionicHopf.DolbeaultDerivative
