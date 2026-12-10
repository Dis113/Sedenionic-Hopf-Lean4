import SedenionicHopf.ComplexHarmonic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Calculus of the actual planar Laplacian

Linearity is proved by differentiating local identities for the first
real Fréchet derivative. The squared-norm calculation and the vanishing
Laplacian of a holomorphic function's real part use the actual derivatives.
-/

noncomputable section

namespace SedenionicHopf.LaplacianCalculus

open Filter Complex
open scoped Topology RealInnerProductSpace
open ComplexHarmonic

/-- The actual Laplacian depends only on the germ of the function. -/
theorem laplacian_congr {v w : ℂ → ℝ} {z : ℂ} (h : v =ᶠ[𝓝 z] w) :
    laplacian v z = laplacian w z := by
  have hd : fderiv ℝ v =ᶠ[𝓝 z] fderiv ℝ w := h.fderiv
  unfold laplacian
  rw [hd.fderiv_eq]

private theorem differentiableAt_fderiv {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) : DifferentiableAt ℝ (fderiv ℝ v) z :=
  ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Additivity of the literal Laplacian for real `C²` functions. -/
theorem laplacian_add {v w : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (hw : ContDiffAt ℝ 2 w z) :
    laplacian (fun x => v x + w x) z = laplacian v z + laplacian w z := by
  have heq : fderiv ℝ (fun x => v x + w x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ v x + fderiv ℝ w x) := by
    filter_upwards [hv.eventually (by norm_num), hw.eventually (by norm_num)] with x hx hy
    exact fderiv_add (hx.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num))
  unfold laplacian
  rw [heq.fderiv_eq, fderiv_add (differentiableAt_fderiv hv) (differentiableAt_fderiv hw)]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- Subtraction of actual real Laplacians. -/
theorem laplacian_sub {v w : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (hw : ContDiffAt ℝ 2 w z) :
    laplacian (fun x => v x - w x) z = laplacian v z - laplacian w z := by
  have heq : fderiv ℝ (fun x => v x - w x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ v x - fderiv ℝ w x) := by
    filter_upwards [hv.eventually (by norm_num), hw.eventually (by norm_num)] with x hx hy
    exact fderiv_sub (hx.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num))
  unfold laplacian
  rw [heq.fderiv_eq, fderiv_sub (differentiableAt_fderiv hv) (differentiableAt_fderiv hw)]
  simp only [ContinuousLinearMap.sub_apply]
  ring

/-- Multiplication of a real `C²` function by a real constant. -/
theorem laplacian_const_mul {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (c : ℝ) :
    laplacian (fun x => c * v x) z = c * laplacian v z := by
  have heq : fderiv ℝ (fun x => c * v x) =ᶠ[𝓝 z]
      (fun x => c • fderiv ℝ v x) := by
    filter_upwards [hv.eventually (by norm_num)] with x hx
    exact fderiv_const_mul (hx.differentiableAt (by norm_num)) c
  unfold laplacian
  rw [heq.fderiv_eq, fderiv_const_smul (differentiableAt_fderiv hv)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A constant has zero actual Laplacian. -/
@[simp] theorem laplacian_const (c : ℝ) (z : ℂ) :
    laplacian (fun _ => c) z = 0 := by
  simp [laplacian]

/-- The literal real Laplacian of the Euclidean squared norm is four. -/
@[simp] theorem laplacian_norm_sq (z : ℂ) :
    laplacian (fun x : ℂ => ‖x‖ ^ 2) z = 4 := by
  have hfirst : fderiv ℝ (fun x : ℂ => ‖x‖ ^ 2) =
      (fun x => innerSL ℝ x + innerSL ℝ x) := by
    funext x
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    simp only [two_smul]
  have hd : HasFDerivAt (fun x : ℂ => innerSL ℝ x + innerSL ℝ x)
      ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) + innerSL ℝ) z :=
    (innerSL ℝ).hasFDerivAt.add (innerSL ℝ).hasFDerivAt
  unfold laplacian
  rw [hfirst, hd.fderiv]
  norm_num [innerSL_apply, Complex.inner]

/-- The same squared-norm calculation with a real coefficient. -/
theorem laplacian_cmul_norm_sq (c : ℝ) (z : ℂ) :
    laplacian (fun x : ℂ => c * ‖x‖ ^ 2) z = 4 * c := by
  rw [laplacian_const_mul (contDiff_norm_sq ℝ).contDiffAt c, laplacian_norm_sq]
  ring

/-- Subtracting the quadratic flat potential subtracts its exact Laplacian. -/
theorem laplacian_sub_cmul_norm_sq {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (c : ℝ) :
    laplacian (fun x => v x - c * ‖x‖ ^ 2) z = laplacian v z - 4 * c := by
  have hw : ContDiffAt ℝ 2 (fun x : ℂ => c * ‖x‖ ^ 2) z :=
    contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
  rw [laplacian_sub hv hw, laplacian_cmul_norm_sq]

/-- The manuscript's flat potential has normalization `π ‖z‖²`. -/
theorem laplacian_sub_pi_norm_sq {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) :
    laplacian (fun x => v x - Real.pi * ‖x‖ ^ 2) z = laplacian v z - 4 * Real.pi :=
  laplacian_sub_cmul_norm_sq hv Real.pi

private theorem fderiv_re_apply {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (v : ℂ) :
    fderiv ℝ (fun x => (F x).re) z v = (v * deriv F z).re := by
  have hd := reCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def, reCLM_apply] at hd
  rw [hd.fderiv]
  simp [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul]

private theorem second_fderiv_re_apply {F : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun x => (F x).re)) z v v =
      (v * v * deriv (deriv F) z).re := by
  have hf : DifferentiableAt ℂ F z := (hF z hz).differentiableAt (hU.mem_nhds hz)
  have hdf : DifferentiableAt ℂ (deriv F) z :=
    (hF.deriv hU z hz).differentiableAt (hU.mem_nhds hz)
  have hc : ContDiffAt ℂ 2 F z := (hF.contDiffOn hU).contDiffAt (hU.mem_nhds hz)
  have hcr : ContDiffAt ℝ 2 (fun x => (F x).re) z :=
    reCLM.contDiff.contDiffAt.comp z (hc.restrict_scalars ℝ)
  have heq : (fun x => fderiv ℝ (fun y => (F y).re) x v) =ᶠ[𝓝 z]
      (fun x => (v * deriv F x).re) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact fderiv_re_apply ((hF x hx).differentiableAt (hU.mem_nhds hx)) v
  have happ : fderiv ℝ (fun x => fderiv ℝ (fun y => (F y).re) x v) z v =
      fderiv ℝ (fderiv ℝ (fun y => (F y).re)) z v v := by
    rw [fderiv_clm_apply (differentiableAt_fderiv hcr) (differentiableAt_const v)]
    simp
  rw [← happ, heq.fderiv_eq]
  have hd := reCLM.hasFDerivAt.comp z
    ((hdf.hasFDerivAt.const_mul v).restrictScalars ℝ)
  simp only [Function.comp_def, reCLM_apply] at hd
  rw [hd.fderiv]
  simp [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul,
    mul_assoc]

/-- The real part of an actual holomorphic scalar function has zero
real Laplacian on its open domain. -/
theorem laplacian_re_eq_zero {F : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U) :
    laplacian (fun x => (F x).re) z = 0 := by
  unfold laplacian
  rw [second_fderiv_re_apply hU hF hz 1, second_fderiv_re_apply hU hF hz I]
  simp

end SedenionicHopf.LaplacianCalculus
