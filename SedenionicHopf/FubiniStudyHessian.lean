import SedenionicHopf.MixedComplexHessian
import SedenionicHopf.DirectionalFubiniStudy
import SedenionicHopf.ControlledHolomorphicGauge
import SedenionicHopf.LaplacianCalculus

/-!
# Actual mixed Hessians and the directional Fubini--Study metric

The diagonal mixed Hessian is obtained by restricting the real potential
to an affine complex line and taking its actual Laplacian. This identifies
the Hessian of the logarithmic norm error with the metric deficit.
-/

namespace SedenionicHopf.FubiniStudyHessian

open Complex Metric Set Filter
open scoped Topology RealInnerProductSpace ComplexConjugate
open MixedComplexHessian ComplexHarmonic

noncomputable section

section LineCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private theorem second_fderiv_affine_line {v : V → ℝ} {U : Set V} {x : V}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (hx : x ∈ U)
    (u : V) (a b : ℂ) :
    fderiv ℝ (fderiv ℝ (fun ζ : ℂ => v (x + ζ • u))) 0 a b =
      fderiv ℝ (fderiv ℝ v) x (a • u) (b • u) := by
  let L : ℂ →L[ℝ] V :=
    ((1 : ℂ →L[ℂ] ℂ).smulRight u).restrictScalars ℝ
  let γ : ℂ → V := fun ζ => x + ζ • u
  have hγ (ζ : ℂ) : HasFDerivAt γ L ζ := by
    simpa only [γ, L, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply] using
      (L.hasFDerivAt.const_add x : HasFDerivAt (fun ζ => x + L ζ) L ζ)
  have hV : ContDiffAt ℝ 2 v x := hv.contDiffAt (hU.mem_nhds hx)
  have hD : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun ζ : ℂ => v (γ ζ)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ => (fderiv ℝ v (γ ζ)).comp L) := by
    have hcont : Continuous γ := by dsimp [γ]; fun_prop
    filter_upwards [(hU.preimage hcont).mem_nhds
      (show (0 : ℂ) ∈ γ ⁻¹' U by simpa [γ] using hx)] with ζ hζ
    exact (((hv.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hζ)).hasFDerivAt.comp ζ (hγ ζ)).fderiv
  have hd : HasFDerivAt (fun ζ : ℂ => fderiv ℝ v (γ ζ))
      ((fderiv ℝ (fderiv ℝ v) x).comp L) 0 := by
    have hD' : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) (γ 0) := by
      simpa [γ] using hD.hasFDerivAt
    exact hD'.comp (0 : ℂ) (hγ 0)
  have hcomp := hd.clm_comp (hasFDerivAt_const L (0 : ℂ))
  change fderiv ℝ (fderiv ℝ (fun ζ : ℂ => v (γ ζ))) 0 a b = _
  rw [heq.fderiv_eq, hcomp.fderiv]
  simp [L]

/-- Restriction to an affine complex line computes the two real diagonal
directions of the actual Hessian. -/
theorem laplacian_affine_line {v : V → ℝ} {U : Set V} {x : V}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (hx : x ∈ U) (u : V) :
    laplacian (fun ζ : ℂ => v (x + ζ • u)) 0 =
      fderiv ℝ (fderiv ℝ v) x u u +
        fderiv ℝ (fderiv ℝ v) x (I • u) (I • u) := by
  unfold laplacian
  rw [second_fderiv_affine_line hU hv hx u 1 1,
    second_fderiv_affine_line hU hv hx u I I]
  simp only [one_smul]

/-- The diagonal mixed Hessian is one quarter of the actual line Laplacian. -/
theorem mixedHessian_self_eq_laplacian {v : V → ℝ} {U : Set V} {x : V}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (hx : x ∈ U) (u : V) :
    mixedHessian v x u u =
      (laplacian (fun ζ : ℂ => v (x + ζ • u)) 0 : ℂ) / 4 := by
  have hsym := (hv.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
  rw [laplacian_affine_line hU hv hx]
  unfold mixedHessian
  rw [hsym (I • u) u]
  simp

end LineCalculus

section HilbertPotential

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

private theorem second_fderiv_norm_sq (x u w : V) :
    fderiv ℝ (fderiv ℝ (fun y : V => ‖y‖ ^ 2)) x u w = 2 * ⟪u, w⟫ := by
  have hfirst : fderiv ℝ (fun y : V => ‖y‖ ^ 2) =
      (fun y => innerSL ℝ y + innerSL ℝ y) := by
    funext y
    rw [(hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv]
    simp only [two_smul]
  have hd : HasFDerivAt (fun y : V => innerSL ℝ y + innerSL ℝ y)
      ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) + innerSL ℝ) x :=
    (innerSL ℝ).hasFDerivAt.add (innerSL ℝ).hasFDerivAt
  rw [hfirst, hd.fderiv]
  simp [innerSL_apply, two_mul]

/-- The quadratic flat potential has its expected actual line Laplacian. -/
theorem laplacian_affine_norm_sq (x u : V) :
    laplacian (fun ζ : ℂ => ‖x + ζ • u‖ ^ 2) 0 = 4 * ‖u‖ ^ 2 := by
  rw [laplacian_affine_line isOpen_univ (contDiff_norm_sq ℝ).contDiffOn
    (mem_univ x) u, second_fderiv_norm_sq, second_fderiv_norm_sq]
  simp only [real_inner_self_eq_norm_sq, norm_smul, norm_I, one_mul]
  ring

variable [CompleteSpace E]

/-- Holomorphicity and nonvanishing give the actual real regularity of
the logarithmic norm on the source domain. -/
theorem contDiffOn_log_norm_sq {F : V → E} {U : Set V}
    (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ x ∈ U, F x ≠ 0) :
    ContDiffOn ℝ 2 (fun x => Real.log (‖F x‖ ^ 2)) U := by
  have hc : ContDiffOn ℂ 2 F U := hF.contDiffOn_of_completeSpace
  exact ((hc.restrict_scalars ℝ).norm_sq ℝ).log
    (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 x hx)))

/-- The actual logarithmic-norm mixed Hessian on the diagonal computes
`π` times the directional Fubini--Study metric. -/
theorem mixedHessian_log_norm_sq_self {F : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0) (hx : x ∈ U) (u : V) :
    mixedHessian (fun y => Real.log (‖F y‖ ^ 2)) x u u =
      (Real.pi * DirectionalFubiniStudy.directionalMetric F x u : ℝ) := by
  rw [mixedHessian_self_eq_laplacian hU (contDiffOn_log_norm_sq hF h0) hx]
  have hm := DirectionalFubiniStudy.metricDensity_line_eq hU hF.differentiableOn hx (h0 x hx) u
  unfold FubiniStudyMetric.metricDensity FubiniStudyPotential.potential at hm
  apply Complex.ext
  · simp only [Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_im]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hm ⊢
    nlinarith [hm]
  · simp

/-- The actual error potential is twice continuously differentiable. -/
theorem contDiffOn_potentialError {F : V → E} {U : Set V}
    (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ x ∈ U, F x ≠ 0) :
    ContDiffOn ℝ 2 (ControlledHolomorphicGauge.potentialError F) U :=
  (contDiffOn_log_norm_sq hF h0).sub
    (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)

/-- Exact diagonal identity between the actual mixed Hessian of the flat
potential error and the actual directional metric deficit. -/
theorem mixedHessian_potentialError_self {F : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0) (hx : x ∈ U) (u : V) :
    mixedHessian (ControlledHolomorphicGauge.potentialError F) x u u =
      (Real.pi * (DirectionalFubiniStudy.directionalMetric F x u - ‖u‖ ^ 2) : ℝ) := by
  rw [mixedHessian_self_eq_laplacian hU (contDiffOn_potentialError hF h0) hx]
  have hγc : ContDiff ℂ 2 (fun ζ : ℂ => x + ζ • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ := hγc.restrict_scalars ℝ
  have hlog : ContDiffAt ℝ 2 (fun ζ : ℂ => Real.log (‖F (x + ζ • u)‖ ^ 2)) 0 := by
    have hlocal := (contDiffOn_log_norm_sq hF h0).contDiffAt (hU.mem_nhds hx)
    have hlocal' : ContDiffAt ℝ 2 (fun y => Real.log (‖F y‖ ^ 2))
        (x + (0 : ℂ) • u) := by simpa using hlocal
    exact hlocal'.comp (0 : ℂ) hγ.contDiffAt
  have hnorm : ContDiffAt ℝ 2 (fun ζ : ℂ => ‖x + ζ • u‖ ^ 2) 0 :=
    (contDiff_norm_sq ℝ).contDiffAt.comp (0 : ℂ) hγ.contDiffAt
  change ((laplacian (fun ζ : ℂ => Real.log (‖F (x + ζ • u)‖ ^ 2) -
    Real.pi * ‖x + ζ • u‖ ^ 2) 0 : ℝ) : ℂ) / 4 = _
  rw [LaplacianCalculus.laplacian_sub hlog (contDiffAt_const.mul hnorm),
    LaplacianCalculus.laplacian_const_mul hnorm, laplacian_affine_norm_sq]
  have hm := DirectionalFubiniStudy.metricDensity_line_eq hU hF.differentiableOn hx (h0 x hx) u
  unfold FubiniStudyMetric.metricDensity FubiniStudyPotential.potential at hm
  have hL : laplacian (fun ζ : ℂ => Real.log (‖F (x + ζ • u)‖ ^ 2)) 0 =
      4 * Real.pi * DirectionalFubiniStudy.directionalMetric F x u := by
    apply (div_eq_iff (by positivity : 4 * Real.pi ≠ 0)).mp at hm
    nlinarith [hm]
  rw [hL]
  push_cast
  ring

end HilbertPotential

end
end SedenionicHopf.FubiniStudyHessian
