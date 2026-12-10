import SedenionicHopf.CauchyProjection
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A genuine central Cauchy--Pompeiu estimate

The antiholomorphic derivative is defined from the real Fréchet derivative.
The error of the actual boundary Cauchy projection is estimated by applying
the real Green formula on a logarithmic rectangle and shrinking the inner
circle. No projection error identity is an assumption.
-/

namespace SedenionicHopf.CauchyProjectionError

open Complex Metric Set MeasureTheory Filter
open scoped Real Topology Interval ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

/-- The actual antiholomorphic derivative, expressed through real derivatives. -/
def barDerivative (f : ℂ → E) (z : ℂ) : E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)

omit [CompleteSpace E] in
private theorem real_linear_exp_identity (L : ℂ →L[ℝ] E) (z : ℂ) :
    I • L z - L (I * z) =
      (2 * I * conj z) • ((2 : ℂ)⁻¹ • (L 1 + I • L I)) := by
  have hL (w : ℂ) : L w = (w.re : ℂ) • L 1 + (w.im : ℂ) • L I := by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hc : conj z = (z.re : ℂ) - (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hL z, hL (I * z), hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, zero_add, zero_sub, Complex.ofReal_neg]
  match_scalars
  all_goals
    ring_nf
    norm_num [Complex.I_sq]
    try ring

omit [CompleteSpace E] in
/-- At the center, the contour integral is the normalized angular average. -/
theorem projection_center_eq_mean {R : ℝ} (hR : R ≠ 0) (f : ℂ → E) :
    CauchyProjection.projection R f 0 =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), I • f (circleMap 0 R θ) := by
  unfold CauchyProjection.projection circleIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [deriv_circleMap, sub_zero, smul_smul]
  congr 1
  have hne : circleMap (0 : ℂ) R θ ≠ 0 := circleMap_ne_center hR
  field_simp [hne]

private theorem exp_mem_closedBall {a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hw : w ∈ [[a, b]] ×ℂ [[0, 2 * Real.pi]]) :
    Complex.exp w ∈ closedBall 0 (Real.exp b) := by
  have hx : w.re ≤ b := by
    simpa only [max_eq_right hab] using hw.1.2
  simpa only [mem_closedBall, dist_zero_right, Complex.norm_exp] using Real.exp_le_exp.mpr hx

omit [CompleteSpace E] in
set_option maxHeartbeats 600000 in
/-- Green's formula on the logarithmic rectangle gives an exact annular
identity for the boundary Cauchy projections. -/
theorem projection_sub_projection_eq_integral {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {a b : ℝ} (hab : a ≤ b)
    (hball : closedBall (0 : ℂ) (Real.exp b) ⊆ U) :
    CauchyProjection.projection (Real.exp b) f 0 -
      CauchyProjection.projection (Real.exp a) f 0 =
    (2 * Real.pi * I : ℂ)⁻¹ •
      ∫ x : ℝ in a..b, ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        (2 * I * conj (Complex.exp (x + y * I))) •
          barDerivative f (Complex.exp (x + y * I)) := by
  let Q : Set ℂ := [[a, b]] ×ℂ [[0, 2 * Real.pi]]
  let g : ℂ → E := fun w => f (Complex.exp w)
  let g' : ℂ → ℂ →L[ℝ] E := fun w =>
    (fderiv ℝ f (Complex.exp w)).comp (Complex.exp w • (1 : ℂ →L[ℝ] ℂ))
  have hm : MapsTo Complex.exp Q U := fun w hw => hball (exp_mem_closedBall hab hw)
  have hc : ContinuousOn g Q := hf.continuousOn.comp Complex.continuous_exp.continuousOn hm
  have hd : ∀ w ∈ Ioo (min a b) (max a b) ×ℂ
      Ioo (min 0 (2 * Real.pi)) (max 0 (2 * Real.pi)), HasFDerivAt g (g' w) w := by
    intro w hw
    have hwQ : w ∈ Q := ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    exact ((hf.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hm hwQ))).hasFDerivAt.comp w
      (Complex.hasStrictFDerivAt_exp_real w).hasFDerivAt
  have hg' : ContinuousOn g' Q :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
      Complex.continuous_exp.continuousOn hm).clm_comp
        (Complex.continuous_exp.smul continuous_const).continuousOn
  have hFlow : ContinuousOn (fun w => I • g' w 1 - g' w I) Q :=
    ((hg'.clm_apply continuousOn_const).const_smul I).sub
      (hg'.clm_apply continuousOn_const)
  have hQ : IsCompact Q := isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_Icc : IsClosed (uIcc a b)).reProdIm isClosed_Icc,
      (isBounded_Icc _ _).reProdIm (isBounded_Icc _ _)⟩
  have hi : IntegrableOn (fun w => I • g' w 1 - g' w I) Q :=
    hFlow.integrableOn_compact hQ
  have hGreen := Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    g g' ⟨a, 0⟩ ⟨b, 2 * Real.pi⟩ hc hd hi
  have hflow (w : ℂ) : I • g' w 1 - g' w I =
      (2 * I * conj (Complex.exp w)) • barDerivative f (Complex.exp w) := by
    simpa only [g', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul, mul_one, mul_comm (Complex.exp w) I,
      barDerivative] using real_linear_exp_identity (fderiv ℝ f (Complex.exp w)) (Complex.exp w)
  have hBoundary :
      (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), I • f (circleMap 0 (Real.exp b) y)) -
        (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), I • f (circleMap 0 (Real.exp a) y)) =
      ∫ x : ℝ in a..b, ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        (2 * I * conj (Complex.exp (x + y * I))) •
          barDerivative f (Complex.exp (x + y * I)) := by
    simpa [g, circleMap, Complex.exp_periodic _, ← Complex.exp_add, hflow,
      ← intervalIntegral.integral_smul] using hGreen
  rw [projection_center_eq_mean (Real.exp_ne_zero b),
    projection_center_eq_mean (Real.exp_ne_zero a), ← smul_sub, hBoundary]

omit [CompleteSpace E] in
/-- Quantitative comparison of two concentric boundary projections, first in
the logarithmic radii used by Green's formula. -/
theorem norm_projection_exp_sub_exp_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {a b ε : ℝ} (hab : a ≤ b)
    (hball : closedBall (0 : ℂ) (Real.exp b) ⊆ U) (hε : 0 ≤ ε)
    (hbar : ∀ z ∈ closedBall (0 : ℂ) (Real.exp b), ‖barDerivative f z‖ ≤ ε) :
    ‖CauchyProjection.projection (Real.exp b) f 0 -
      CauchyProjection.projection (Real.exp a) f 0‖ ≤ 2 * ε * (Real.exp b - Real.exp a) := by
  let F : ℝ → ℝ → E := fun x y =>
    (2 * I * conj (Complex.exp (x + y * I))) • barDerivative f (Complex.exp (x + y * I))
  have hinner (x : ℝ) (hx : x ∈ uIoc a b) :
      ‖∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F x y‖ ≤ 4 * Real.pi * ε * Real.exp x := by
    have hxb : x ≤ b := by simpa only [max_eq_right hab] using hx.2
    have hpoint (y : ℝ) : ‖F x y‖ ≤ 2 * ε * Real.exp x := by
      have hmem : Complex.exp (x + y * I) ∈ closedBall (0 : ℂ) (Real.exp b) := by
        rw [mem_closedBall, dist_zero_right, Complex.norm_exp]
        simpa using Real.exp_le_exp.mpr hxb
      have hn : ‖F x y‖ = 2 * Real.exp x * ‖barDerivative f (Complex.exp (x + y * I))‖ := by
        simp [F, norm_smul, norm_mul, Complex.norm_exp]
      rw [hn]
      calc
        2 * Real.exp x * ‖barDerivative f (Complex.exp (x + y * I))‖ ≤
            2 * Real.exp x * ε := mul_le_mul_of_nonneg_left (hbar _ hmem) (by positivity)
        _ = 2 * ε * Real.exp x := by ring
    calc
      ‖∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F x y‖ ≤
          (2 * ε * Real.exp x) * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hpoint y)
      _ = 4 * Real.pi * ε * Real.exp x := by
        rw [sub_zero, abs_of_pos Real.two_pi_pos]
        ring
  have houter : ‖∫ x : ℝ in a..b, ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F x y‖ ≤
      4 * Real.pi * ε * (Real.exp b - Real.exp a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (a := a) (b := b) (μ := volume)
      (f := fun x => ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F x y)
      (g := fun x => (4 * Real.pi * ε) * Real.exp x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        exact hinner x hx)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul, integral_exp,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hε)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)))] at h
    exact h
  rw [projection_sub_projection_eq_integral hU hf hab hball, norm_smul]
  have hnorm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_mul, Real.pi_pos.le]
  rw [hnorm]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ x : ℝ in a..b, ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), F x y‖ ≤
        (2 * Real.pi)⁻¹ * (4 * Real.pi * ε * (Real.exp b - Real.exp a)) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 2 * ε * (Real.exp b - Real.exp a) := by
      field_simp [Real.pi_ne_zero]
      ring

omit [CompleteSpace E] in
/-- The annular error bound for arbitrary positive inner and outer radii. -/
theorem norm_projection_sub_projection_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {r R ε : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hball : closedBall (0 : ℂ) R ⊆ U) (hε : 0 ≤ ε)
    (hbar : ∀ z ∈ closedBall (0 : ℂ) R, ‖barDerivative f z‖ ≤ ε) :
    ‖CauchyProjection.projection R f 0 - CauchyProjection.projection r f 0‖ ≤
      2 * ε * (R - r) := by
  have hR : 0 < R := hr.trans_le hrR
  have h := norm_projection_exp_sub_exp_le hU hf (Real.log_le_log hr hrR)
    (by simpa only [Real.exp_log hR] using hball) hε
    (by simpa only [Real.exp_log hR] using hbar)
  simpa only [Real.exp_log hr, Real.exp_log hR] using h

/-- Subtracting a constant commutes with the actual central projection. -/
theorem projection_center_sub_const {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : CircleIntegrable f 0 R) (y : E) :
    CauchyProjection.projection R (fun ζ => f ζ - y) 0 =
      CauchyProjection.projection R f 0 - y := by
  have hi : IntervalIntegrable (fun θ : ℝ => I • f (circleMap 0 R θ)) volume 0 (2 * Real.pi) :=
    (show IntervalIntegrable (fun θ : ℝ => f (circleMap 0 R θ)) volume 0 (2 * Real.pi)
      from hf).smul I
  have hc : CauchyProjection.projection R (fun _ : ℂ => y) 0 = y :=
    CauchyProjection.projection_eq (differentiable_const y).diffContOnCl (mem_ball_self hR)
  calc
    CauchyProjection.projection R (fun ζ => f ζ - y) 0 =
        (2 * Real.pi * I : ℂ)⁻¹ •
          ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), I • (f (circleMap 0 R θ) - y) :=
      projection_center_eq_mean hR.ne' _
    _ = (2 * Real.pi * I : ℂ)⁻¹ •
        ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), I • f (circleMap 0 R θ)) -
          ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), I • y) := by
      congr 1
      simp_rw [smul_sub]
      exact intervalIntegral.integral_sub hi (intervalIntegrable_const)
    _ = CauchyProjection.projection R f 0 -
        CauchyProjection.projection R (fun _ : ℂ => y) 0 := by
      rw [smul_sub, ← projection_center_eq_mean hR.ne' f,
        ← projection_center_eq_mean hR.ne' (fun _ : ℂ => y)]
    _ = CauchyProjection.projection R f 0 - y := by rw [hc]

/-- Uniform closeness to a constant on the circle controls the central mean. -/
theorem norm_projection_center_sub_le {R M : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hf : CircleIntegrable f 0 R) (y : E)
    (hBound : ∀ ζ ∈ sphere (0 : ℂ) R, ‖f ζ - y‖ ≤ M) :
    ‖CauchyProjection.projection R f 0 - y‖ ≤ M := by
  rw [← projection_center_sub_const hR hf y]
  have h := CauchyProjection.norm_projection_le (r := 0) (z := (0 : ℂ))
    (f := fun ζ => f ζ - y) hR (by simp) hBound
  simpa only [sub_zero, div_self hR.ne', one_mul] using h

/-- The central Cauchy--Pompeiu error, proved from the actual real derivative.
Only `C¹` regularity on an open neighborhood of the closed disk is assumed. -/
theorem norm_projection_sub_center_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ} (hR : 0 < R)
    (hball : closedBall (0 : ℂ) R ⊆ U) (hε : 0 ≤ ε)
    (hbar : ∀ z ∈ closedBall (0 : ℂ) R, ‖barDerivative f z‖ ≤ ε) :
    ‖CauchyProjection.projection R f 0 - f 0‖ ≤ 2 * R * ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  have hzero : (0 : ℂ) ∈ U := hball (mem_closedBall_self hR.le)
  have hc0 : ContinuousAt f 0 := hf.continuousOn.continuousAt (hU.mem_nhds hzero)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc0 η hη
  let r : ℝ := min R (δ / 2)
  have hr : 0 < r := lt_min hR (half_pos hδ)
  have hrR : r ≤ R := min_le_left _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hSphere : sphere (0 : ℂ) r ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall hrR).trans hball)
  have hcircle : CircleIntegrable f 0 r :=
    (hf.continuousOn.mono hSphere).circleIntegrable hr.le
  have hsmall : ‖CauchyProjection.projection r f 0 - f 0‖ ≤ η := by
    apply norm_projection_center_sub_le hr hcircle (f 0)
    intro ζ hζ
    have hd : dist ζ 0 < δ := (mem_sphere.mp hζ).trans_lt hrδ
    simpa only [dist_eq_norm] using (hclose hd).le
  calc
    ‖CauchyProjection.projection R f 0 - f 0‖ ≤
        ‖CauchyProjection.projection R f 0 - CauchyProjection.projection r f 0‖ +
          ‖CauchyProjection.projection r f 0 - f 0‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (CauchyProjection.projection R f 0 - CauchyProjection.projection r f 0)
        (CauchyProjection.projection r f 0 - f 0)
    _ ≤ 2 * ε * (R - r) + η :=
      add_le_add (norm_projection_sub_projection_le hU hf hr hrR hball hε hbar) hsmall
    _ ≤ 2 * R * ε + η := by nlinarith [mul_nonneg hε hr.le]

/-- The same central estimate with the potential minus its projection. -/
theorem norm_center_sub_projection_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ} (hR : 0 < R)
    (hball : closedBall (0 : ℂ) R ⊆ U) (hε : 0 ≤ ε)
    (hbar : ∀ z ∈ closedBall (0 : ℂ) R, ‖barDerivative f z‖ ≤ ε) :
    ‖f 0 - CauchyProjection.projection R f 0‖ ≤ 2 * R * ε := by
  rw [norm_sub_rev]
  exact norm_projection_sub_center_le hU hf hR hball hε hbar

end
end SedenionicHopf.CauchyProjectionError
