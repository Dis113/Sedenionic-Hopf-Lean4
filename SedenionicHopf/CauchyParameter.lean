import SedenionicHopf.CauchyProjection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Holomorphic parameters in the actual Cauchy projection

The statements below differentiate the literal contour integral. The input
is allowed to be nonholomorphic in the integration variable. Holomorphicity
in the other variables is preserved, and the derivative is the contour
integral of the actual parameter derivative.
-/

namespace SedenionicHopf.CauchyParameter

open Set Metric MeasureTheory Filter Complex
open scoped Topology Real

noncomputable section

variable {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual Fréchet derivative in the parameter, with the circle variable
held fixed. -/
def parameterDerivative (F : V → ℂ → E) (x : V) (ζ : ℂ) : V →L[ℂ] E :=
  fderiv ℂ (fun y => F y ζ) x

private def contourIntegrand (F : V → ℂ → E) (R : ℝ) (x : V) (t : ℝ) : E :=
  (circleMap 0 R t * I) • F x (circleMap 0 R t)

private def contourDerivative (F : V → ℂ → E) (R : ℝ) (x : V) (t : ℝ) : V →L[ℂ] E :=
  (circleMap 0 R t * I) • parameterDerivative F x (circleMap 0 R t)

/-- A contour integral is complex differentiable in a finite-dimensional
parameter when the actual parameter derivatives are jointly continuous on
the parameter domain and the integration circle. No holomorphicity in the
circle variable is required. -/
theorem hasFDerivAt_circleIntegral {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere 0 R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere 0 R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {x : V} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∮ ζ in C(0, R), F y ζ)
      (∮ ζ in C(0, R), parameterDerivative F x ζ) x := by
  letI : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r : ℝ := a / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrU : closedBall x r ⊆ U := by
    apply (closedBall_subset_ball (show r < a by dsimp [r]; linarith)).trans hsub
  let K : Set (V × ℝ) := closedBall x r ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := (isCompact_closedBall x r).prod isCompact_Icc
  have hc : Continuous (fun p : V × ℝ => (p.1, circleMap 0 R p.2)) :=
    continuous_fst.prodMk ((continuous_circleMap 0 R).comp continuous_snd)
  have hm : MapsTo (fun p : V × ℝ => (p.1, circleMap 0 R p.2)) K
      (U ×ˢ sphere 0 R) := by
    intro p hp
    exact ⟨hrU hp.1, circleMap_mem_sphere _ hR _⟩
  have hD : ContinuousOn (fun p : V × ℝ => contourDerivative F R p.1 p.2) K := by
    exact (((continuous_circleMap 0 R).comp continuous_snd).mul
      continuous_const).continuousOn.smul (hDF.comp hc.continuousOn hm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hint {y : V} (hy : y ∈ U) : Integrable (contourIntegrand F R y) μ := by
    have hcF : ContinuousOn (fun t : ℝ => F y (circleMap 0 R t))
        (Icc 0 (2 * Real.pi)) := by
      apply hF.comp (continuous_const.prodMk (continuous_circleMap 0 R)).continuousOn
      intro t ht
      exact ⟨hy, circleMap_mem_sphere _ hR _⟩
    have hci : ContinuousOn (contourIntegrand F R y) (Icc 0 (2 * Real.pi)) :=
      (((continuous_circleMap 0 R).mul continuous_const).continuousOn.smul hcF)
    exact (hci.intervalIntegrable_of_Icc Real.two_pi_pos.le).1
  have hDx : ContinuousOn (contourDerivative F R x) (Icc 0 (2 * Real.pi)) := by
    apply hD.comp (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨mem_closedBall_self hr.le, ht⟩
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := μ) (F := contourIntegrand F R)
    (F' := contourDerivative F R) (bound := fun _ => C) hr
    (by
      filter_upwards [ball_mem_nhds x hr] with y hy
      exact (hint (hrU (ball_subset_closedBall hy))).aestronglyMeasurable)
    (hint hx)
    (hDx.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro y hy
      exact hC (y, t) ⟨ball_subset_closedBall hy, ⟨ht.1.le, ht.2⟩⟩)
    (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro y hy
      exact ((hhol _ (circleMap_mem_sphere _ hR _)).differentiableAt
        (hU.mem_nhds (hrU (ball_subset_closedBall hy)))).hasFDerivAt.const_smul _)
  simpa only [circleIntegral, deriv_circleMap, intervalIntegral.integral_of_le
    Real.two_pi_pos.le, contourIntegrand, contourDerivative, μ] using hdiff

private theorem boundary_ne_interior {R : ℝ} {ζ z : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) R) (hz : z ∈ ball (0 : ℂ) R) : ζ - z ≠ 0 := by
  intro h
  have heq : ζ = z := sub_eq_zero.mp h
  subst ζ
  have hs : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hζ
  have hb : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
  linarith

/-- Jointly continuous boundary data give a continuous contour integral in
arbitrary topological parameters. -/
theorem continuousOn_circleIntegral {X : Type*} [TopologicalSpace X]
    {U : Set X} {R : ℝ} {F : X → ℂ → E} (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R)) :
    ContinuousOn (fun x => ∮ ζ in C(0, R), F x ζ) U := by
  rw [continuousOn_iff_continuous_restrict]
  have hmap : Continuous (fun q : U × ℝ => ((q.1 : X), circleMap 0 R q.2)) := by
    fun_prop
  have hv : Continuous (fun q : U × ℝ => F (q.1 : X) (circleMap 0 R q.2)) :=
    hF.comp_continuous hmap
      (fun q => ⟨q.1.property, circleMap_mem_sphere _ hR _⟩)
  have hi : Continuous (fun q : U × ℝ =>
      (circleMap 0 R q.2 * I) • F (q.1 : X) (circleMap 0 R q.2)) :=
    (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).smul hv
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : U) (t : ℝ) =>
      (circleMap 0 R t * I) • F (x : X) (circleMap 0 R t)) hi 0 (2 * Real.pi)
  simpa only [circleIntegral, deriv_circleMap] using hc

/-- Joint continuity of the actual Cauchy projection in arbitrary topological
parameters and in its interior evaluation point. Only joint continuity of
the input on the parameter set and integration circle is assumed. -/
theorem continuousOn_projection_joint {X : Type*} [TopologicalSpace X]
    {U : Set X} {R : ℝ} {F : X → ℂ → E} (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R)) :
    ContinuousOn (fun p : X × ℂ => CauchyProjection.projection R (F p.1) p.2)
      (U ×ˢ ball (0 : ℂ) R) := by
  rw [continuousOn_iff_continuous_restrict]
  let T := U ×ˢ ball (0 : ℂ) R
  have hmap : Continuous (fun q : T × ℝ =>
      ((q.1 : X × ℂ).1, circleMap 0 R q.2)) := by fun_prop
  have hv : Continuous (fun q : T × ℝ => F (q.1 : X × ℂ).1 (circleMap 0 R q.2)) :=
    hF.comp_continuous hmap (fun q => ⟨q.1.property.1, circleMap_mem_sphere _ hR _⟩)
  have hk : Continuous (fun q : T × ℝ => (circleMap 0 R q.2 - (q.1 : X × ℂ).2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro q
    exact boundary_ne_interior (circleMap_mem_sphere _ hR _) q.1.property.2
  have hi : Continuous (fun q : T × ℝ =>
      (circleMap 0 R q.2 * I) •
        ((circleMap 0 R q.2 - (q.1 : X × ℂ).2)⁻¹ •
          F (q.1 : X × ℂ).1 (circleMap 0 R q.2))) :=
    (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).smul (hk.smul hv)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : T) (t : ℝ) =>
      (circleMap 0 R t * I) • ((circleMap 0 R t - (p : X × ℂ).2)⁻¹ •
        F (p : X × ℂ).1 (circleMap 0 R t))) hi 0 (2 * Real.pi)
  simpa only [CauchyProjection.projection, circleIntegral, deriv_circleMap] using
    hc.const_smul (2 * Real.pi * I : ℂ)⁻¹

/-- Differentiation commutes with the literal Cauchy projection in an
independent holomorphic parameter. The right side projects the actual
Fréchet derivative, with values in continuous complex linear maps. -/
theorem hasFDerivAt_projection_parameter {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere 0 R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere 0 R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {x : V} (hx : x ∈ U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasFDerivAt (fun y => CauchyProjection.projection R (F y) z)
      (CauchyProjection.projection R (parameterDerivative F x) z) x := by
  let G : V → ℂ → E := fun y ζ => (ζ - z)⁻¹ • F y ζ
  have hk : ContinuousOn (fun p : V × ℂ => (p.2 - z)⁻¹)
      (U ×ˢ sphere (0 : ℂ) R) :=
    (continuous_snd.sub continuous_const).continuousOn.inv₀
      (fun p hp => boundary_ne_interior hp.2 hz)
  have hDG {y : V} (hy : y ∈ U) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) R) :
      parameterDerivative G y ζ = (ζ - z)⁻¹ • parameterDerivative F y ζ := by
    exact fderiv_const_smul ((hhol ζ hζ).differentiableAt (hU.mem_nhds hy)) _
  have hG : ContinuousOn (fun p : V × ℂ => G p.1 p.2) (U ×ˢ sphere 0 R) :=
    hk.smul hF
  have hDGcont : ContinuousOn (fun p : V × ℂ => parameterDerivative G p.1 p.2)
      (U ×ˢ sphere 0 R) := by
    apply (hk.smul hDF).congr
    intro p hp
    exact hDG hp.1 hp.2
  have hGhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun y => G y ζ) U :=
    fun ζ hζ => (hhol ζ hζ).const_smul _
  have h := (hasFDerivAt_circleIntegral hU hR hG hDGcont hGhol hx).const_smul
    (2 * Real.pi * I : ℂ)⁻¹
  have heq : (∮ ζ in C(0, R), parameterDerivative G x ζ) =
      ∮ ζ in C(0, R), (ζ - z)⁻¹ • parameterDerivative F x ζ :=
    circleIntegral.integral_congr hR (fun ζ hζ => hDG hx hζ)
  rw [heq] at h
  exact h

/-- The parameter derivative is the projection of the input parameter
derivative, as an equality of actual Fréchet derivatives. -/
theorem fderiv_projection_parameter {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere 0 R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere 0 R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {x : V} (hx : x ∈ U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    fderiv ℂ (fun y => CauchyProjection.projection R (F y) z) x =
      CauchyProjection.projection R (parameterDerivative F x) z :=
  (hasFDerivAt_projection_parameter hU hR hF hDF hhol hx hz).fderiv

/-- Cauchy projection preserves holomorphicity in the independent
parameters under the stated continuous-derivative hypotheses. -/
theorem differentiableOn_projection_parameter {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere 0 R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere 0 R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    DifferentiableOn ℂ (fun y => CauchyProjection.projection R (F y) z) U :=
  fun _ hx =>
    (hasFDerivAt_projection_parameter hU hR hF hDF hhol hx hz).differentiableAt.differentiableWithinAt

/-- The derivative in both the existing parameter and the new evaluation
variable of the actual Cauchy kernel times the boundary data. -/
def jointKernelDerivative (F : V → ℂ → E) (p : V × ℂ) (ζ : ℂ) :
    (V × ℂ) →L[ℂ] E :=
  (ζ - p.2)⁻¹ • (parameterDerivative F p.1 ζ).comp (ContinuousLinearMap.fst ℂ V ℂ) +
    ((-((ζ - p.2) ^ 2)⁻¹) • (0 - ContinuousLinearMap.snd ℂ V ℂ)).smulRight (F p.1 ζ)

omit [FiniteDimensional ℂ V] in
private theorem hasFDerivAt_jointKernel {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U)
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {p : V × ℂ} (hp : p ∈ U ×ˢ ball (0 : ℂ) R)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) R) :
    HasFDerivAt (fun q : V × ℂ => (ζ - q.2)⁻¹ • F q.1 ζ)
      (jointKernelDerivative F p ζ) p := by
  have hscalar := (hasDerivAt_inv (𝕜 := ℂ) (boundary_ne_interior hζ hp.2)).comp_hasFDerivAt p
    ((hasFDerivAt_const (𝕜 := ℂ) ζ p).sub (ContinuousLinearMap.snd ℂ V ℂ).hasFDerivAt)
  have hvector := ((hhol ζ hζ).differentiableAt (hU.mem_nhds hp.1)).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℂ V ℂ).hasFDerivAt
  exact hscalar.smul hvector

omit [FiniteDimensional ℂ V] in
private theorem continuousOn_jointKernelDerivative {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R)) :
    ContinuousOn (fun p : (V × ℂ) × ℂ => jointKernelDerivative F p.1 p.2)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) := by
  have hm : MapsTo (fun p : (V × ℂ) × ℂ => (p.1.1, p.2))
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) (U ×ˢ sphere (0 : ℂ) R) :=
    fun _ hp => ⟨hp.1.1, hp.2⟩
  have hc : Continuous (fun p : (V × ℂ) × ℂ => (p.1.1, p.2)) := by fun_prop
  have hv := hF.comp hc.continuousOn hm
  have hd := hDF.comp hc.continuousOn hm
  have hk : ContinuousOn (fun p : (V × ℂ) × ℂ => (p.2 - p.1.2)⁻¹)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) :=
    (continuous_snd.sub (continuous_snd.comp continuous_fst)).continuousOn.inv₀
      (fun p hp => boundary_ne_interior hp.2 hp.1.2)
  have hdk : ContinuousOn
      (fun p : (V × ℂ) × ℂ =>
        (-((p.2 - p.1.2) ^ 2)⁻¹) • (0 - ContinuousLinearMap.snd ℂ V ℂ))
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) := by
    simpa only [inv_pow] using (hk.pow 2).neg.smul continuousOn_const
  have hb : Continuous (fun q : ((V × ℂ) →L[ℂ] ℂ) × E => q.1.smulRight q.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := V × ℂ) (F := E)).continuous
  exact (hk.smul (hd.clm_comp continuousOn_const)).add
    (hb.comp_continuousOn (hdk.prodMk hv))

/-- The actual joint derivative in the existing parameter and the new
interior Cauchy variable is the integral of `jointKernelDerivative`. -/
theorem hasFDerivAt_projection_joint {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {p : V × ℂ} (hp : p ∈ U ×ˢ ball (0 : ℂ) R) :
    HasFDerivAt (fun q : V × ℂ => CauchyProjection.projection R (F q.1) q.2)
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(0, R), jointKernelDerivative F p ζ) p := by
  let G : (V × ℂ) → ℂ → E := fun p ζ => (ζ - p.2)⁻¹ • F p.1 ζ
  have hU' : IsOpen (U ×ˢ ball (0 : ℂ) R) := hU.prod isOpen_ball
  have hmap : MapsTo (fun p : (V × ℂ) × ℂ => (p.1.1, p.2))
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) (U ×ˢ sphere (0 : ℂ) R) :=
    fun _ hp => ⟨hp.1.1, hp.2⟩
  have hG : ContinuousOn (fun p : (V × ℂ) × ℂ => G p.1 p.2)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) := by
    apply ((continuous_snd.sub (continuous_snd.comp continuous_fst)).continuousOn.inv₀
      (fun p hp => boundary_ne_interior hp.2 hp.1.2)).smul
    exact hF.comp (by fun_prop) hmap
  have heq {p : V × ℂ} (hp : p ∈ U ×ˢ ball (0 : ℂ) R)
      {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) R) :
      parameterDerivative G p ζ = jointKernelDerivative F p ζ :=
    (hasFDerivAt_jointKernel hU hhol hp hζ).fderiv
  have hDG : ContinuousOn (fun p : (V × ℂ) × ℂ => parameterDerivative G p.1 p.2)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ sphere (0 : ℂ) R) := by
    apply (continuousOn_jointKernelDerivative hF hDF).congr
    intro p hp
    exact heq hp.1 hp.2
  have hGhol : ∀ ζ ∈ sphere (0 : ℂ) R,
      DifferentiableOn ℂ (fun p => G p ζ) (U ×ˢ ball (0 : ℂ) R) :=
    fun ζ hζ p hp => (hasFDerivAt_jointKernel hU hhol hp hζ).differentiableAt.differentiableWithinAt
  have h := (hasFDerivAt_circleIntegral hU' hR hG hDG hGhol hp).const_smul
    (2 * Real.pi * I : ℂ)⁻¹
  have hEq : (∮ ζ in C(0, R), parameterDerivative G p ζ) =
      ∮ ζ in C(0, R), jointKernelDerivative F p ζ :=
    circleIntegral.integral_congr hR (fun ζ hζ => heq hp hζ)
  rw [hEq] at h
  exact h

/-- Joint holomorphicity in the existing holomorphic parameters and in the
new interior Cauchy variable. The input need not be holomorphic in the
integration variable, and no separate-holomorphicity theorem is assumed. -/
theorem differentiableOn_projection_joint {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U) :
    DifferentiableOn ℂ (fun p : V × ℂ => CauchyProjection.projection R (F p.1) p.2)
      (U ×ˢ ball (0 : ℂ) R) :=
  fun _ hp =>
    (hasFDerivAt_projection_joint hU hR hF hDF hhol hp).differentiableAt.differentiableWithinAt

/-- Equality of the actual joint Fréchet derivative with its contour formula. -/
theorem fderiv_projection_joint {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U)
    {p : V × ℂ} (hp : p ∈ U ×ˢ ball (0 : ℂ) R) :
    fderiv ℂ (fun q : V × ℂ => CauchyProjection.projection R (F q.1) q.2) p =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(0, R), jointKernelDerivative F p ζ :=
  (hasFDerivAt_projection_joint hU hR hF hDF hhol hp).fderiv

omit [FiniteDimensional ℂ V] in
private theorem continuousOn_jointKernelDerivative_family {X : Type*} [TopologicalSpace X]
    {A : Set X} {U : Set V} {R : ℝ} {F : X → V → ℂ → E}
    (hF : ContinuousOn (fun p : X × (V × ℂ) => F p.1 p.2.1 p.2.2)
      (A ×ˢ (U ×ˢ sphere (0 : ℂ) R)))
    (hDF : ContinuousOn (fun p : X × (V × ℂ) => parameterDerivative (F p.1) p.2.1 p.2.2)
      (A ×ˢ (U ×ˢ sphere (0 : ℂ) R))) :
    ContinuousOn (fun p : (X × (V × ℂ)) × ℂ => jointKernelDerivative (F p.1.1) p.1.2 p.2)
      ((A ×ˢ (U ×ˢ ball (0 : ℂ) R)) ×ˢ sphere (0 : ℂ) R) := by
  have hm : MapsTo (fun p : (X × (V × ℂ)) × ℂ => (p.1.1, (p.1.2.1, p.2)))
      ((A ×ˢ (U ×ˢ ball (0 : ℂ) R)) ×ˢ sphere (0 : ℂ) R)
      (A ×ˢ (U ×ˢ sphere (0 : ℂ) R)) :=
    fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have hc : Continuous (fun p : (X × (V × ℂ)) × ℂ => (p.1.1, (p.1.2.1, p.2))) := by
    fun_prop
  have hv := hF.comp hc.continuousOn hm
  have hd := hDF.comp hc.continuousOn hm
  have hk : ContinuousOn (fun p : (X × (V × ℂ)) × ℂ => (p.2 - p.1.2.2)⁻¹)
      ((A ×ˢ (U ×ˢ ball (0 : ℂ) R)) ×ˢ sphere (0 : ℂ) R) :=
    (continuous_snd.sub (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousOn.inv₀
      (fun p hp => boundary_ne_interior hp.2 hp.1.2.2)
  have hdk : ContinuousOn
      (fun p : (X × (V × ℂ)) × ℂ =>
        (-((p.2 - p.1.2.2) ^ 2)⁻¹) • (0 - ContinuousLinearMap.snd ℂ V ℂ))
      ((A ×ˢ (U ×ˢ ball (0 : ℂ) R)) ×ˢ sphere (0 : ℂ) R) := by
    simpa only [inv_pow] using (hk.pow 2).neg.smul continuousOn_const
  have hb : Continuous (fun q : ((V × ℂ) →L[ℂ] ℂ) × E => q.1.smulRight q.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := V × ℂ) (F := E)).continuous
  exact (hk.smul (hd.clm_comp continuousOn_const)).add
    (hb.comp_continuousOn (hdk.prodMk hv))

/-- The actual joint derivative of the Cauchy projection depends
continuously on any further topological parameters. This is the induction
step that permits repeated projections without differentiating the original
input in its unprocessed coordinates. -/
theorem continuousOn_fderiv_projection_joint_family {X : Type*} [TopologicalSpace X]
    {A : Set X} {U : Set V} {R : ℝ} {F : X → V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : X × (V × ℂ) => F p.1 p.2.1 p.2.2)
      (A ×ˢ (U ×ˢ sphere (0 : ℂ) R)))
    (hDF : ContinuousOn (fun p : X × (V × ℂ) => parameterDerivative (F p.1) p.2.1 p.2.2)
      (A ×ˢ (U ×ˢ sphere (0 : ℂ) R)))
    (hhol : ∀ a ∈ A, ∀ ζ ∈ sphere (0 : ℂ) R,
      DifferentiableOn ℂ (fun x => F a x ζ) U) :
    ContinuousOn (fun q : X × (V × ℂ) =>
      fderiv ℂ (fun p : V × ℂ => CauchyProjection.projection R (F q.1 p.1) p.2) q.2)
      (A ×ˢ (U ×ˢ ball (0 : ℂ) R)) := by
  have hD := continuousOn_jointKernelDerivative_family hF hDF
  have hc : ContinuousOn (fun q : X × (V × ℂ) =>
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(0, R), jointKernelDerivative (F q.1) q.2 ζ)
      (A ×ˢ (U ×ˢ ball (0 : ℂ) R)) :=
    (continuousOn_circleIntegral (X := X × (V × ℂ))
      (F := fun q ζ => jointKernelDerivative (F q.1) q.2 ζ) hR hD).const_smul _
  apply hc.congr
  intro q hq
  have hFa : ContinuousOn (fun p : V × ℂ => F q.1 p.1 p.2) (U ×ˢ sphere (0 : ℂ) R) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨hq.1, hp⟩)
  have hDFa : ContinuousOn (fun p : V × ℂ => parameterDerivative (F q.1) p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R) :=
    hDF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨hq.1, hp⟩)
  exact fderiv_projection_joint hU hR hFa hDFa (hhol q.1 hq.1) hq.2

/-- The Cauchy projection is complex `C¹` jointly in the existing holomorphic
parameters and the interior evaluation point. -/
theorem contDiffOn_projection_joint {U : Set V} {R : ℝ} {F : V → ℂ → E}
    (hU : IsOpen U) (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) R))
    (hDF : ContinuousOn (fun p : V × ℂ => parameterDerivative F p.1 p.2)
      (U ×ˢ sphere (0 : ℂ) R))
    (hhol : ∀ ζ ∈ sphere (0 : ℂ) R, DifferentiableOn ℂ (fun x => F x ζ) U) :
    ContDiffOn ℂ 1 (fun p : V × ℂ => CauchyProjection.projection R (F p.1) p.2)
      (U ×ˢ ball (0 : ℂ) R) := by
  have hDFfamily := continuousOn_fderiv_projection_joint_family
    (X := Unit) (A := univ) (F := fun _ => F) hU hR
    (hF.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    (hDF.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    (fun _ _ => hhol)
  have hD : ContinuousOn
      (fderiv ℂ (fun p : V × ℂ => CauchyProjection.projection R (F p.1) p.2))
      (U ×ˢ ball (0 : ℂ) R) :=
    hDFfamily.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hp => ⟨mem_univ (), hp⟩)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (hU.prod isOpen_ball)).2
  exact ⟨differentiableOn_projection_joint hU hR hF hDF hhol, by simp, contDiffOn_zero.mpr hD⟩

end
end SedenionicHopf.CauchyParameter
