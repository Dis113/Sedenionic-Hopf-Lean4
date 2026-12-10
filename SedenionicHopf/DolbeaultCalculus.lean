import SedenionicHopf.DolbeaultDerivative
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Chain rules and the Cauchy--Riemann converse

These are rules for the actual real-Fréchet antiholomorphic derivative,
including a converse giving complex differentiability when it vanishes.
-/

namespace SedenionicHopf.DolbeaultDerivative

open Complex Set Filter
open scoped ContDiff Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem complex_smul_decomp (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (I • v) := by
  have hr (r : ℝ) (w : V) : (r : ℂ) • w = r • w := by
    exact IsScalarTower.algebraMap_smul ℂ r w
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * I) • v := by rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul, mul_smul, hr, hr]

private def complexLinearOfCommutes (L : V →L[ℝ] E)
    (hI : ∀ v, L (I • v) = I • L v) : V →L[ℂ] E where
  toFun := L
  map_add' := L.map_add
  map_smul' := by
    intro c v
    rw [complex_smul_decomp c v, map_add, map_smul, map_smul, hI]
    exact (complex_smul_decomp c (L v)).symm
  cont := L.continuous

/-- The actual Cauchy--Riemann converse in a complex normed space. -/
theorem differentiableAt_of_dbar_eq_zero {f : V → E} {x : V}
    (hf : DifferentiableAt ℝ f x) (hbar : ∀ u, dbar f x u = 0) :
    DifferentiableAt ℂ f x := by
  have hI : ∀ u, fderiv ℝ f x (I • u) = I • fderiv ℝ f x u := by
    intro u
    have hs : fderiv ℝ f x u + I • fderiv ℝ f x (I • u) = 0 := by
      have h := hbar u
      rw [dbar_apply] at h
      exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
    have ht := congrArg (fun v : E => I • v) hs
    have ht' : I • fderiv ℝ f x u - fderiv ℝ f x (I • u) = 0 := by
      simpa [smul_add, smul_smul, Complex.I_sq, sub_eq_add_neg] using ht
    exact (sub_eq_zero.mp ht').symm
  apply (differentiableAt_iff_restrictScalars ℝ hf).mpr
  exact ⟨complexLinearOfCommutes (fderiv ℝ f x) hI, rfl⟩

omit [IsScalarTower ℝ ℂ V] in
/-- Chain rule through a genuinely holomorphic one-variable outer map. -/
theorem dbar_comp_hasDerivAt {c : V → ℂ} {g : ℂ → E} {g' : E} {x : V}
    (hc : DifferentiableAt ℝ c x) (hg : HasDerivAt g g' (c x)) (u : V) :
    dbar (fun y => g (c y)) x u = dbar c x u • g' := by
  have hd := (hg.hasFDerivAt.restrictScalars ℝ).comp x hc.hasFDerivAt
  have hfd : fderiv ℝ (fun y => g (c y)) x =
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g').restrictScalars ℝ).comp
        (fderiv ℝ c x) := hd.fderiv
  simp only [dbar_apply, hfd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  change (2 : ℂ)⁻¹ •
      ((fderiv ℝ c x u) • g' + I • ((fderiv ℝ c x (I • u)) • g')) =
    ((2 : ℂ)⁻¹ * (fderiv ℝ c x u + I * fderiv ℝ c x (I • u))) • g'
  module

theorem dbar_const_smul {f : V → E} {x : V}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) (u : V) :
    dbar (fun y => c • f y) x u = c • dbar f x u := by
  have hc : dbar (fun _ : V => c) x u = 0 :=
    dbar_eq_zero_of_differentiableAt (differentiableAt_const c) u
  simpa [hc] using dbar_smul (differentiableAt_const c) hf u

omit [IsScalarTower ℝ ℂ V] in
/-- The logarithmic derivative on the ordinary slit-plane branch. -/
theorem dbar_log {c : V → ℂ} {x : V} (hc : DifferentiableAt ℝ c x)
    (hlog : c x ∈ slitPlane) (u : V) :
    dbar (fun y => Complex.log (c y)) x u = (c x)⁻¹ * dbar c x u := by
  rw [dbar_comp_hasDerivAt hc (Complex.hasDerivAt_log hlog)]
  simp [smul_eq_mul, mul_comm]

omit [IsScalarTower ℝ ℂ V] in
/-- Exponential rescaling has the actual expected antiholomorphic derivative. -/
theorem dbar_exp_neg {c : V → ℂ} {x : V} (hc : DifferentiableAt ℝ c x) (u : V) :
    dbar (fun y => Complex.exp (-c y)) x u =
      -Complex.exp (-c x) * dbar c x u := by
  have hg : HasDerivAt (fun z : ℂ => Complex.exp (-z))
      (-Complex.exp (-c x)) (c x) := by
    simpa using (Complex.hasDerivAt_exp (-c x)).comp (c x) (hasDerivAt_id (c x)).neg
  rw [dbar_comp_hasDerivAt hc hg]
  simp [smul_eq_mul, mul_comm]

/-- A scalar solution of the actual Dolbeault equation removes the
antiholomorphic derivative of an actual vector-valued frame. -/
theorem differentiableAt_exp_neg_smul {S : V → E} {c : V → ℂ} {x : V}
    (hS : DifferentiableAt ℝ S x) (hc : DifferentiableAt ℝ c x)
    (hbar : ∀ u, dbar S x u = dbar c x u • S x) :
    DifferentiableAt ℂ (fun y => Complex.exp (-c y) • S y) x := by
  have hexpD : DifferentiableAt ℂ Complex.exp (-c x) := Complex.differentiable_exp _
  have hexp : DifferentiableAt ℝ (fun y => Complex.exp (-c y)) x :=
    DifferentiableAt.comp x (f := fun y => -c y) (hexpD.restrictScalars ℝ) hc.neg
  apply differentiableAt_of_dbar_eq_zero (hexp.smul hS)
  intro u
  rw [dbar_smul hexp hS, hbar u, dbar_exp_neg hc]
  module

end
end SedenionicHopf.DolbeaultDerivative
