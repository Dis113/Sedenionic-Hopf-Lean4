import SedenionicHopf.DolbeaultDirections

/-! # Actual Dolbeault derivatives under complex linear coordinates -/

namespace SedenionicHopf.DolbeaultDerivative

open Complex Filter
open scoped ContDiff Topology

noncomputable section

variable {V W E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual antiholomorphic derivative transforms under a genuinely
holomorphic change of source coordinates by its complex derivative. -/
theorem dbar_comp_hasFDerivAt {f : W → E} {g : V → W} {x : V}
    {g' : V →L[ℂ] W} (hf : DifferentiableAt ℝ f (g x))
    (hg : HasFDerivAt g g' x) (u : V) :
    dbar (fun y => f (g y)) x u = dbar f (g x) (g' u) := by
  have hd := hf.hasFDerivAt.comp x (hg.restrictScalars ℝ)
  have he : fderiv ℝ (fun y => f (g y)) x =
      (fderiv ℝ f (g x)).comp (g'.restrictScalars ℝ) := hd.fderiv
  rw [dbar_apply, he, dbar_apply]
  change (2 : ℂ)⁻¹ • (fderiv ℝ f (g x) (g' u) +
      I • fderiv ℝ f (g x) (g' (I • u))) = _
  rw [map_smul]

/-- Restricting to an affine complex line reads off the actual
antiholomorphic directional derivative at its center. -/
theorem dbar_affine_line_zero {f : V → E} {x : V}
    (hf : DifferentiableAt ℝ f x) (u : V) :
    dbar (fun t : ℂ => f (x + t • u)) 0 1 = dbar f x u := by
  have hg : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
  have h := dbar_comp_hasFDerivAt (by simpa using hf) hg.hasFDerivAt (1 : ℂ)
  simpa using h

/-- Equality on the whole affine line suffices to identify the actual
antiholomorphic derivative in that one direction. -/
theorem dbar_eq_of_affine_line_eq {f g : V → E} {x u : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : ∀ t : ℂ, f (x + t • u) = g (x + t • u)) :
    dbar f x u = dbar g x u := by
  rw [← dbar_affine_line_zero hf u, ← dbar_affine_line_zero hg u]
  exact congrArg (fun h : ℂ → E => dbar h 0 1) (funext heq)

/-- A basis-sized scalar Dolbeault solution already suffices for the
actual exponential gauge to be holomorphic. -/
theorem differentiableAt_exp_neg_smul_of_basis {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ V) {S : V → E} {c : V → ℂ} {x : V}
    (hS : DifferentiableAt ℝ S x) (hc : DifferentiableAt ℝ c x)
    (hbar : ∀ i, dbar S x (b i) = dbar c x (b i) • S x) :
    DifferentiableAt ℂ (fun y => Complex.exp (-c y) • S y) x := by
  have hexpD : DifferentiableAt ℂ Complex.exp (-c x) := Complex.differentiable_exp _
  have hexp : DifferentiableAt ℝ (fun y => Complex.exp (-c y)) x :=
    DifferentiableAt.comp x (f := fun y => -c y) (hexpD.restrictScalars ℝ) hc.neg
  apply differentiableAt_of_dbar_basis_eq_zero b (hexp.smul hS)
  intro i
  rw [dbar_smul hexp hS, hbar i, dbar_exp_neg hc]
  module

end
end SedenionicHopf.DolbeaultDerivative
