import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Holomorphic radial integration and a quantitative real potential

The function constructed here is the literal integral of a complex linear
form along the radial segment. Its complex differentiability follows from
the regularity of the input form. No closedness of that form is required.
The real potential estimate follows from the actual real derivative defect
and the fundamental theorem of calculus.
-/

namespace SedenionicHopf.HolomorphicRadialGauge

open MeasureTheory Metric Set Filter
open scoped Topology Interval

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Integration of the form `g` along the segment from zero to `z`. -/
def radialIntegral (g : V → V →L[ℂ] ℂ) (z : V) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, g ((t : ℂ) • z) z

@[simp]
theorem radialIntegral_zero (g : V → V →L[ℂ] ℂ) : radialIntegral g 0 = 0 := by
  simp [radialIntegral]

private theorem norm_smul_le (z : V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(t : ℂ) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg z) ht.2

theorem radial_mem_ball {R : ℝ} {z : V} (hz : z ∈ ball 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • z ∈ ball 0 R := by
  simpa only [mem_ball, dist_zero_right] using
    (norm_smul_le z ht).trans_lt (by simpa only [mem_ball, dist_zero_right] using hz)

theorem continuousOn_integrand {R : ℝ} {g : V → V →L[ℂ] ℂ}
    (hg : ContinuousOn g (ball 0 R)) {z : V} (hz : z ∈ ball 0 R) :
    ContinuousOn (fun t : ℝ => g ((t : ℂ) • z) z) (Icc 0 1) := by
  exact (hg.comp (Complex.continuous_ofReal.smul continuous_const).continuousOn
    (fun t ht => radial_mem_ball hz ht)).clm_apply continuousOn_const

theorem integrable_integrand {R : ℝ} {g : V → V →L[ℂ] ℂ}
    (hg : ContinuousOn g (ball 0 R)) {z : V} (hz : z ∈ ball 0 R) :
    IntervalIntegrable (fun t : ℝ => g ((t : ℂ) • z) z) volume 0 1 :=
  (continuousOn_integrand hg hz).intervalIntegrable_of_Icc zero_le_one

private def integrandDeriv (g : V → V →L[ℂ] ℂ) (z : V) (t : ℝ) : V →L[ℂ] ℂ :=
  g ((t : ℂ) • z) + (t : ℂ) • (fderiv ℂ g ((t : ℂ) • z)).flip z

private theorem hasFDerivAt_integrand {R : ℝ} {g : V → V →L[ℂ] ℂ}
    (hg : ContDiffOn ℂ 1 g (ball 0 R)) {z : V} (hz : z ∈ ball 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun x : V => g ((t : ℂ) • x) x) (integrandDeriv g z t) z := by
  have hg' := (hg.differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds (radial_mem_ball hz ht))
  convert (hg'.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (t : ℂ))).clm_apply
    (hasFDerivAt_id z) using 1
  ext w
  simp [integrandDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

private theorem continuousOn_integrandDeriv {R : ℝ} {g : V → V →L[ℂ] ℂ}
    (hg : ContDiffOn ℂ 1 g (ball 0 R)) {r : ℝ} (hr : r < R) :
    ContinuousOn (fun p : V × ℝ => integrandDeriv g p.1 p.2)
      (closedBall 0 r ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : V × ℝ => (p.2 : ℂ) • p.1)
      (closedBall 0 r ×ˢ Icc 0 1) (ball 0 R) := by
    intro p hp
    apply radial_mem_ball _ hp.2
    exact mem_ball.mpr ((mem_closedBall.mp hp.1).trans_lt hr)
  have hc : Continuous (fun p : V × ℝ => (p.2 : ℂ) • p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
  have hd := (hg.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp
    hc.continuousOn hm
  have hf := (ContinuousLinearMap.flipₗᵢ ℂ V V ℂ).continuous.comp_continuousOn hd
  exact (hg.continuousOn.comp hc.continuousOn hm).add
    ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
      (hf.clm_apply continuous_fst.continuousOn))

/-- The literal radial integral is holomorphic on the ball. Only one continuous
complex derivative of the input form is needed. -/
theorem differentiableOn_radialIntegral [FiniteDimensional ℂ V]
    {R : ℝ} {g : V → V →L[ℂ] ℂ} (hg : ContDiffOn ℂ 1 g (ball 0 R)) :
    DifferentiableOn ℂ (radialIntegral g) (ball 0 R) := by
  letI : ProperSpace V := FiniteDimensional.proper ℂ V
  intro z hz
  have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
  obtain ⟨r, hzr, hrR⟩ := exists_between hzR
  let K : Set (V × ℝ) := closedBall 0 r ×ˢ Icc 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : V) r).prod isCompact_Icc
  have hD := continuousOn_integrandDeriv hg hrR
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hnear {x : V} (hx : x ∈ ball z (r - ‖z‖)) : ‖x‖ < r := by
    have hx' : ‖x - z‖ < r - ‖z‖ := by simpa only [mem_ball, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - z) z
    linarith
  have hnearR {x : V} (hx : x ∈ ball z (r - ‖z‖)) : x ∈ ball 0 R := by
    simpa only [mem_ball, dist_zero_right] using (hnear hx).trans hrR
  have hint {x : V} (hx : x ∈ ball 0 R) :
      Integrable (fun t : ℝ => g ((t : ℂ) • x) x) μ :=
    (integrable_integrand hg.continuousOn hx).1
  have hdcont : ContinuousOn (integrandDeriv g z) (Icc 0 1) := by
    apply hD.comp (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hzr.le, ht⟩
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := μ) (F := fun x t => g ((t : ℂ) • x) x)
    (F' := integrandDeriv g) (bound := fun _ => C) (sub_pos.mpr hzr)
    (by
      filter_upwards [ball_mem_nhds z (sub_pos.mpr hzr)] with x hx
      exact (hint (hnearR hx)).aestronglyMeasurable)
    (hint hz)
    (hdcont.intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro x hx
      exact hC (x, t) ⟨by simpa only [mem_closedBall, dist_zero_right] using (hnear hx).le,
        ⟨ht.1.le, ht.2⟩⟩)
    (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro x hx
      exact hasFDerivAt_integrand hg (hnearR hx) ⟨ht.1.le, ht.2⟩)
  have heq : radialIntegral g = fun x => ∫ t, g ((t : ℂ) • x) x ∂μ := by
    funext x
    exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  exact hdiff.differentiableAt.differentiableWithinAt

/-- An analytic input form satisfies the regularity needed for radial integration. -/
theorem differentiableOn_radialIntegral_of_analytic [FiniteDimensional ℂ V]
    {R : ℝ} {g : V → V →L[ℂ] ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 R)) :
    DifferentiableOn ℂ (radialIntegral g) (ball 0 R) :=
  differentiableOn_radialIntegral hg.contDiffOn_of_completeSpace

section RealPotential

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private theorem hasDerivAt_radial_segment (z : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) • z) z t := by
  have heq : (fun s : ℝ => (s : ℂ) • z) = fun s : ℝ => s • z := by
    funext s
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) s z).symm
  rw [heq]
  simpa using (hasDerivAt_id t).smul_const z

/-- Quantitative radial integration of the actual real derivative defect. -/
theorem abs_sub_re_radialIntegral_le {R ε : ℝ} {v : V → ℝ}
    {g : V → V →L[ℂ] ℂ} (hv : ContDiffOn ℝ 1 v (ball 0 R))
    (hg : ContinuousOn g (ball 0 R))
    (hdefect : ∀ x ∈ ball 0 R, ∀ w : V,
      |fderiv ℝ v x w - 2 * (g x w).re| ≤ ε * ‖w‖)
    {z : V} (hz : z ∈ ball 0 R) :
    |v z - v 0 - 2 * (radialIntegral g z).re| ≤ ε * ‖z‖ := by
  let a : ℝ → ℝ := fun t => fderiv ℝ v ((t : ℂ) • z) z
  let b : ℝ → ℝ := fun t => 2 * (g ((t : ℂ) • z) z).re
  have ha : ContinuousOn a (Icc 0 1) := by
    apply ((hv.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp
      (Complex.continuous_ofReal.smul continuous_const).continuousOn
      (fun t ht => radial_mem_ball hz ht)).clm_apply continuousOn_const
  have hi := integrable_integrand hg hz
  have hb : ContinuousOn b (Icc 0 1) :=
    continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn (continuousOn_integrand hg hz))
  have haI : IntervalIntegrable a volume 0 1 := ha.intervalIntegrable_of_Icc zero_le_one
  have hbI : IntervalIntegrable b volume 0 1 := hb.intervalIntegrable_of_Icc zero_le_one
  have hFTC : (∫ t : ℝ in (0 : ℝ)..1, a t) = v z - v 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => v ((t : ℂ) • z)) (f' := a)
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
        exact ((hv.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (radial_mem_ball hz ht'))).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_radial_segment z t)) haI
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul] using h
  have hRe : (∫ t : ℝ in (0 : ℝ)..1, (g ((t : ℂ) • z) z).re) =
      (radialIntegral g z).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  have hEq : v z - v 0 - 2 * (radialIntegral g z).re =
      ∫ t : ℝ in (0 : ℝ)..1, (a t - b t) := by
    rw [intervalIntegral.integral_sub haI hbI, hFTC]
    simp only [b, intervalIntegral.integral_const_mul, hRe]
  rw [hEq, ← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := ε * ‖z‖) (f := fun t => a t - b t)
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      simpa only [a, b, Real.norm_eq_abs] using hdefect _ (radial_mem_ball hz ht') z)
  simpa using hbound

/-- Exact real potential recovery when the derivative defect vanishes. -/
theorem eq_re_radialIntegral {R : ℝ} {v : V → ℝ} {g : V → V →L[ℂ] ℂ}
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) (hg : ContinuousOn g (ball 0 R))
    (hderiv : ∀ x ∈ ball 0 R, ∀ w : V, fderiv ℝ v x w = 2 * (g x w).re)
    {z : V} (hz : z ∈ ball 0 R) :
    v z = v 0 + 2 * (radialIntegral g z).re := by
  have h := abs_sub_re_radialIntegral_le (ε := 0) hv hg
    (fun x hx w => by rw [hderiv x hx w]; simp) hz
  have he : v z - v 0 - 2 * (radialIntegral g z).re = 0 :=
    abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
  linarith

/-- A zero derivative defect produces an actual holomorphic potential,
normalized to vanish at the center. -/
theorem exists_holomorphic_potential [FiniteDimensional ℂ V]
    {R : ℝ} {v : V → ℝ} {g : V → V →L[ℂ] ℂ}
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) (hg : ContDiffOn ℂ 1 g (ball 0 R))
    (hderiv : ∀ x ∈ ball 0 R, ∀ w : V, fderiv ℝ v x w = 2 * (g x w).re) :
    ∃ H : V → ℂ, DifferentiableOn ℂ H (ball 0 R) ∧ H 0 = 0 ∧
      ∀ z ∈ ball 0 R, v z = v 0 + 2 * (H z).re := by
  exact ⟨radialIntegral g, differentiableOn_radialIntegral hg, radialIntegral_zero g,
    fun _ hz => eq_re_radialIntegral hv hg.continuousOn hderiv hz⟩

end RealPotential

section Scalar

/-- The complex linear form whose coefficient is `a z`. -/
def scalarForm (a : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  a z • ContinuousLinearMap.id ℂ ℂ

@[simp]
theorem scalarForm_apply (a : ℂ → ℂ) (z w : ℂ) : scalarForm a z w = a z * w := by
  simp [scalarForm]

/-- The one-dimensional radial integral, with no choice of a primitive. -/
def scalarRadialIntegral (a : ℂ → ℂ) : ℂ → ℂ := radialIntegral (scalarForm a)

theorem scalarRadialIntegral_eq_integral (a : ℂ → ℂ) (z : ℂ) :
    scalarRadialIntegral a z = ∫ t : ℝ in (0 : ℝ)..1, z * a ((t : ℂ) * z) := by
  simp [scalarRadialIntegral, radialIntegral, scalarForm, mul_comm]

@[simp]
theorem scalarRadialIntegral_zero (a : ℂ → ℂ) : scalarRadialIntegral a 0 = 0 :=
  radialIntegral_zero _

/-- In one variable, mere holomorphy of the coefficient suffices: the Cauchy
formula supplies its continuous complex derivative. -/
theorem differentiableOn_scalarRadialIntegral {R : ℝ} {a : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ball 0 R)) :
    DifferentiableOn ℂ (scalarRadialIntegral a) (ball 0 R) := by
  have hg : ContDiffOn ℂ 1 (scalarForm a) (ball 0 R) :=
    (ha.contDiffOn isOpen_ball).smul contDiffOn_const
  exact differentiableOn_radialIntegral hg

theorem analyticOnNhd_scalarRadialIntegral {R : ℝ} {a : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ball 0 R)) :
    AnalyticOnNhd ℂ (scalarRadialIntegral a) (ball 0 R) :=
  (differentiableOn_scalarRadialIntegral ha).analyticOnNhd isOpen_ball

theorem abs_sub_re_scalarRadialIntegral_le {R ε : ℝ} {v : ℂ → ℝ} {a : ℂ → ℂ}
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) (ha : ContinuousOn a (ball 0 R))
    (hdefect : ∀ x ∈ ball 0 R, ∀ w : ℂ,
      |fderiv ℝ v x w - 2 * (a x * w).re| ≤ ε * ‖w‖)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    |v z - v 0 - 2 * (scalarRadialIntegral a z).re| ≤ ε * ‖z‖ := by
  apply abs_sub_re_radialIntegral_le hv (ha.smul continuousOn_const) _ hz
  simpa only [scalarForm_apply] using hdefect

theorem eq_re_scalarRadialIntegral {R : ℝ} {v : ℂ → ℝ} {a : ℂ → ℂ}
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) (ha : ContinuousOn a (ball 0 R))
    (hderiv : ∀ x ∈ ball 0 R, ∀ w : ℂ, fderiv ℝ v x w = 2 * (a x * w).re)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    v z = v 0 + 2 * (scalarRadialIntegral a z).re := by
  apply eq_re_radialIntegral hv (ha.smul continuousOn_const) _ hz
  simpa only [scalarForm_apply] using hderiv

end Scalar

end
end SedenionicHopf.HolomorphicRadialGauge
