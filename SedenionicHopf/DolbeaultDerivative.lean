import SedenionicHopf.CauchyProjectionError
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-!
# Actual antiholomorphic directional derivatives

The operator below is defined from the real Fréchet derivative.  Its
second derivatives commute by symmetry of the real Hessian.  It agrees
with the one-variable operator used by the Cauchy--Green construction.
-/

namespace SedenionicHopf.DolbeaultDerivative

open Complex Set Filter
open scoped ContDiff Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Extract the antiholomorphic derivative in one fixed direction from
an actual real continuous linear derivative. -/
def dbarLinear (u : V) : (V →L[ℝ] E) →L[ℝ] E :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ E u +
    I • ContinuousLinearMap.apply ℝ E (I • u))

/-- The actual antiholomorphic directional derivative of a map. -/
def dbar (f : V → E) (x u : V) : E := dbarLinear u (fderiv ℝ f x)

omit [IsScalarTower ℝ ℂ V] in
theorem dbar_apply (f : V → E) (x u : V) :
    dbar f x u = (2 : ℂ)⁻¹ •
      (fderiv ℝ f x u + I • fderiv ℝ f x (I • u)) := rfl

omit [IsScalarTower ℝ ℂ V] in
/-- Real `C²` regularity differentiates the actual antiholomorphic field. -/
theorem hasFDerivAt_dbar {f : V → E} {x : V} (hf : ContDiffAt ℝ 2 f x) (u : V) :
    HasFDerivAt (fun y => dbar f y u)
      ((dbarLinear u).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  exact (dbarLinear u).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt

omit [IsScalarTower ℝ ℂ V] in
theorem fderiv_dbar {f : V → E} {x : V} (hf : ContDiffAt ℝ 2 f x) (u w : V) :
    fderiv ℝ (fun y => dbar f y u) x w =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) x w u +
        I • fderiv ℝ (fderiv ℝ f) x w (I • u)) := by
  rw [(hasFDerivAt_dbar hf u).fderiv]
  rfl

omit [IsScalarTower ℝ ℂ V] in
/-- Antiholomorphic directional derivatives commute for actual real
`C²` maps, by symmetry of the real second Fréchet derivative. -/
theorem dbar_comm {f : V → E} {x : V} (hf : ContDiffAt ℝ 2 f x) (u w : V) :
    dbar (fun y => dbar f y u) x w = dbar (fun y => dbar f y w) x u := by
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  change (2 : ℂ)⁻¹ •
      (fderiv ℝ (fun y => dbar f y u) x w +
        I • fderiv ℝ (fun y => dbar f y u) x (I • w)) =
    (2 : ℂ)⁻¹ •
      (fderiv ℝ (fun y => dbar f y w) x u +
        I • fderiv ℝ (fun y => dbar f y w) x (I • u))
  rw [fderiv_dbar hf u w, fderiv_dbar hf u (I • w),
    fderiv_dbar hf w u, fderiv_dbar hf w (I • u)]
  rw [hsym w u, hsym w (I • u), hsym (I • w) u, hsym (I • w) (I • u)]
  module

/-- Actual holomorphic maps have vanishing antiholomorphic derivative. -/
theorem dbar_eq_zero_of_differentiableAt {f : V → E} {x : V}
    (hf : DifferentiableAt ℂ f x) (u : V) : dbar f x u = 0 := by
  rw [dbar_apply, hf.fderiv_restrictScalars ℝ]
  simp [smul_smul, Complex.I_sq]

/-- The derivative agrees with the existing actual one-variable
`barDerivative` after restriction to an affine complex line. -/
theorem barDerivative_affine_line [CompleteSpace E]
    {f : V → E} {x u : V} {z : ℂ}
    (hf : DifferentiableAt ℝ f (x + z • u)) :
    CauchyProjectionError.barDerivative (fun ζ : ℂ => f (x + ζ • u)) z =
      dbar f (x + z • u) u := by
  have hline : HasDerivAt (fun ζ : ℂ => x + ζ • u) u z := by
    simpa using ((hasDerivAt_id z).smul_const u).const_add x
  have hd := hf.hasFDerivAt.comp z (hline.hasFDerivAt.restrictScalars ℝ)
  have hfd : fderiv ℝ (fun ζ : ℂ => f (x + ζ • u)) z =
      (fderiv ℝ f (x + z • u)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ) := hd.fderiv
  unfold CauchyProjectionError.barDerivative
  rw [hfd]
  simp [dbar_apply]

omit [IsScalarTower ℝ ℂ V] in
/-- On an open domain, the antiholomorphic derivative loses one real
derivative, with the expected interpretation at smooth order. -/
theorem contDiffOn_dbar {f : V → E} {U : Set V} {r s : WithTop ℕ∞}
    (hU : IsOpen U) (hf : ContDiffOn ℝ s f U) (hrs : r + 1 ≤ s) (u : V) :
    ContDiffOn ℝ r (fun x => dbar f x u) U := by
  change ContDiffOn ℝ r ((dbarLinear (E := E) u) ∘ fderiv ℝ f) U
  exact (dbarLinear (E := E) u).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU hrs)

omit [IsScalarTower ℝ ℂ V] in
/-- Equality near a point preserves the actual antiholomorphic derivative. -/
theorem dbar_congr_of_eventuallyEq {f g : V → E} {x : V}
    (hfg : f =ᶠ[𝓝 x] g) (u : V) : dbar f x u = dbar g x u := by
  rw [dbar_apply, dbar_apply, hfg.fderiv_eq]

omit [IsScalarTower ℝ ℂ V] in
theorem dbar_add {f g : V → E} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : V) :
    dbar (fun y => f y + g y) x u = dbar f x u + dbar g x u := by
  unfold dbar
  rw [fderiv_add hf hg, map_add]

omit [IsScalarTower ℝ ℂ V] in
theorem dbar_sub {f g : V → E} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : V) :
    dbar (fun y => f y - g y) x u = dbar f x u - dbar g x u := by
  unfold dbar
  rw [fderiv_sub hf hg, map_sub]

omit [IsScalarTower ℝ ℂ V] in
/-- The actual product rule, with complex scalar multiplication in the
target and real differentiability of both factors. -/
theorem dbar_smul {c : V → ℂ} {f : V → E} {x : V}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (u : V) :
    dbar (fun y => c y • f y) x u = c x • dbar f x u + dbar c x u • f x := by
  have hd := hc.hasFDerivAt.smul hf.hasFDerivAt
  simp only [dbar_apply, hd.fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

end
end SedenionicHopf.DolbeaultDerivative
