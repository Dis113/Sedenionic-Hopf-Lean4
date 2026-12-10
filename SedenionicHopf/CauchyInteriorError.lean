import SedenionicHopf.CauchyProjectionError
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform interior error of the actual Cauchy projection

The boundary circle is contracted towards the evaluation point. The real
fundamental theorem of calculus and Fubini identify its change with the
antiholomorphic derivative. The tangential derivative integrates to zero
by periodicity. This gives a uniform estimate on the entire open disk.
-/

namespace SedenionicHopf.CauchyInteriorError

open Complex Metric Set MeasureTheory Filter
open scoped Real Topology Interval ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem real_linear_mul_identity (L : ℂ →L[ℝ] E) (a b : ℂ) :
    a • L b - L (a * b) =
      (a * conj b - conj (a * b)) •
        ((2 : ℂ)⁻¹ • (L 1 + I • L I)) := by
  have hL (w : ℂ) : L w = (w.re : ℂ) • L 1 + (w.im : ℂ) • L I := by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hL b, hL (a * b)]
  match_scalars
  all_goals
    apply Complex.ext <;> simp <;> ring

private theorem norm_real_linear_error_le (L : ℂ →L[ℝ] E) {u q : ℂ}
    (hq : q ≠ 0) {ε : ℝ}
    (hL : ‖(2 : ℂ)⁻¹ • (L 1 + I • L I)‖ ≤ ε) :
    ‖(u / q) • L q - L u‖ ≤ 2 * ‖u‖ * ε := by
  have heq : (u / q) * q = u := div_mul_cancel₀ u hq
  have he := real_linear_mul_identity L (u / q) q
  rw [heq] at he
  rw [he, norm_smul]
  have hc : ‖u / q * conj q - conj (u / q * q)‖ ≤ 2 * ‖u‖ := by
    calc
      ‖u / q * conj q - conj (u / q * q)‖ ≤
          ‖u / q * conj q‖ + ‖conj (u / q * q)‖ := norm_sub_le _ _
      _ = 2 * ‖u‖ := by
        rw [heq]
        simp only [norm_mul, norm_div, Complex.norm_conj]
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq)]
        ring
  rw [heq] at hc
  exact mul_le_mul hc hL (norm_nonneg _) (by positivity)

private theorem segment_mem_closedBall {R : ℝ} {z : ℂ}
    (hz : z ∈ closedBall 0 R) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    z + t • (circleMap 0 R θ - z) ∈ closedBall 0 R := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_closedBall.mp hz)
  have hcircle : circleMap 0 R θ ∈ closedBall (0 : ℂ) R := by
    exact sphere_subset_closedBall (circleMap_mem_sphere _ hR _)
  have h := (convex_closedBall (0 : ℂ) R) hz hcircle
    (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring : 1 - t + t = 1)
  convert h using 1
  module

private theorem circle_sub_ne_zero {R : ℝ} {z : ℂ}
    (hz : z ∈ ball 0 R) (θ : ℝ) : circleMap 0 R θ - z ≠ 0 := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_ball.mp hz).le
  intro heq
  have hsame : circleMap 0 R θ = z := sub_eq_zero.mp heq
  have hs : z ∈ sphere (0 : ℂ) R := hsame ▸ circleMap_mem_sphere 0 hR θ
  exact (ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp hs)

private theorem interval_integral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → E}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in c..d, g x y) =
      ∫ y : ℝ in c..d, ∫ x : ℝ in a..b, g x y := by
  have hi : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have hs := integral_integral_swap hi
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc] using hs

private def sweep (z : ℂ) (R t θ : ℝ) : ℂ :=
  z + t • (circleMap 0 R θ - z)

private theorem continuous_sweep (z : ℂ) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ => sweep z R p.1 p.2) := by
  unfold sweep
  fun_prop

private theorem continuousOn_swept_fderiv {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R : ℝ}
    (hball : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ f (sweep z R p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  exact (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
    (continuous_sweep z R).continuousOn
      (fun p hp => hball (segment_mem_closedBall hz p.1 hp.1 p.2))

variable [CompleteSpace E]

private theorem radial_fundamental {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R : ℝ}
    (hball : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R) (θ : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ - z)) =
      f (circleMap 0 R θ) - f z := by
  have hc : ContinuousOn (fun t : ℝ =>
      fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ - z)) (Icc (0 : ℝ) 1) :=
    ((continuousOn_swept_fderiv hU hf hball hz).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ θ⟩)).clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => f (sweep z R t θ))
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      exact ((hf.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hball (segment_mem_closedBall hz t ht' θ)))).hasFDerivAt.comp_hasDerivAt t
          (by simpa only [sweep, one_smul] using
            (((hasDerivAt_id t).smul_const (circleMap 0 R θ - z)).const_add z)))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simpa [sweep] using hFTC

private theorem tangential_integral_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R : ℝ}
    (hball : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ * I)) = 0 := by
  have hc : Continuous (fun θ : ℝ => circleMap 0 R θ * I) := by fun_prop
  have hL : Continuous (fun θ : ℝ => fderiv ℝ f (sweep z R t θ)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact (continuousOn_swept_fderiv hU hf hball hz).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ => ⟨⟨ht.1.le, ht.2⟩, mem_univ θ⟩)
  have hi : IntervalIntegrable (fun θ : ℝ =>
      fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ * I)) volume 0 (2 * Real.pi) :=
    (hL.clm_apply hc).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ => f (sweep z R t θ))
    (f' := fun θ : ℝ => t • fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ * I))
    (fun θ _ => by
      convert ((hf.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hball (segment_mem_closedBall hz t ⟨ht.1.le, ht.2⟩ θ)))).hasFDerivAt.comp_hasDerivAt θ
          ((((hasDerivAt_circleMap 0 R θ).sub_const z).const_smul t).const_add z) using 1
      simp only [map_smul, sweep])
    (hi.smul t)
  rw [intervalIntegral.integral_smul] at hFTC
  have hperiod : circleMap (0 : ℂ) R (2 * Real.pi) = circleMap 0 R 0 := by
    simpa using periodic_circleMap 0 R 0
  simp only [sweep, hperiod, sub_self] at hFTC
  exact (smul_eq_zero.mp hFTC).resolve_left (ne_of_gt ht.1)

private def boundaryKernel (z : ℂ) (R θ : ℝ) : ℂ :=
  (circleMap 0 R θ * I) / (circleMap 0 R θ - z)

private theorem continuous_boundaryKernel {R : ℝ} {z : ℂ}
    (hz : z ∈ ball 0 R) : Continuous (boundaryKernel z R) := by
  unfold boundaryKernel
  exact ((continuous_circleMap 0 R).mul continuous_const).div
    ((continuous_circleMap 0 R).sub continuous_const)
    (circle_sub_ne_zero hz)

omit [CompleteSpace E] in
private theorem projection_eq_angular_integral (R : ℝ) (f : ℂ → E) (z : ℂ) :
    CauchyProjection.projection R f z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          boundaryKernel z R θ • f (circleMap 0 R θ) := by
  unfold CauchyProjection.projection circleIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [deriv_circleMap, smul_smul]
  rfl

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem continuous_circle_comp {R : ℝ} (hR : 0 ≤ R) {f : ℂ → E}
    (hf : ContinuousOn f (sphere 0 R)) : Continuous (fun θ : ℝ => f (circleMap 0 R θ)) := by
  apply continuous_iff_continuousOn_univ.mpr
  exact hf.comp (continuous_circleMap 0 R).continuousOn
    (fun θ _ => circleMap_mem_sphere 0 hR θ)

private theorem projection_sub_eq_angular_integral {R : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f (sphere 0 R)) {z : ℂ} (hz : z ∈ ball 0 R) :
    CauchyProjection.projection R f z - f z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          boundaryKernel z R θ • (f (circleMap 0 R θ) - f z) := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_ball.mp hz).le
  have hi : IntervalIntegrable (fun θ : ℝ =>
      boundaryKernel z R θ • f (circleMap 0 R θ)) volume 0 (2 * Real.pi) :=
    ((continuous_boundaryKernel hz).smul
      (continuous_circle_comp hR hf)).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun θ : ℝ => boundaryKernel z R θ • f z)
      volume 0 (2 * Real.pi) :=
    ((continuous_boundaryKernel hz).smul continuous_const).intervalIntegrable _ _
  have heq : CauchyProjection.projection R (fun _ : ℂ => f z) z = f z :=
    CauchyProjection.projection_eq (differentiable_const (f z)).diffContOnCl hz
  calc
    CauchyProjection.projection R f z - f z =
        CauchyProjection.projection R f z -
          CauchyProjection.projection R (fun _ : ℂ => f z) z := by rw [heq]
    _ = (2 * Real.pi * I : ℂ)⁻¹ •
        ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), boundaryKernel z R θ • f (circleMap 0 R θ)) -
          ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), boundaryKernel z R θ • f z) := by
      rw [projection_eq_angular_integral, projection_eq_angular_integral, smul_sub]
    _ = _ := by
      rw [← intervalIntegral.integral_sub hi hc]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      exact (smul_sub _ _ _).symm

/-- The actual fixed-circle Cauchy projection approximates a `C¹` input
uniformly throughout the open disk. The only analytic error hypothesis is
the bound on its actual antiholomorphic derivative. -/
theorem norm_projection_sub_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ}
    (hball : closedBall (0 : ℂ) R ⊆ U)
    (hbar : ∀ w ∈ closedBall (0 : ℂ) R,
      ‖CauchyProjectionError.barDerivative f w‖ ≤ ε)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖CauchyProjection.projection R f z - f z‖ ≤ 2 * R * ε := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_ball.mp hz).le
  have hzc : z ∈ closedBall 0 R := ball_subset_closedBall hz
  let B : ℝ → ℝ → E := fun t θ =>
    boundaryKernel z R θ • fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ - z)
  let T : ℝ → ℝ → E := fun t θ =>
    fderiv ℝ f (sweep z R t θ) (circleMap 0 R θ * I)
  have hL := continuousOn_swept_fderiv hU hf hball hzc
  have hBc : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    exact ((continuous_boundaryKernel hz).comp continuous_snd).continuousOn.smul
      ((hL.mono (prod_mono subset_rfl (subset_univ _))).clm_apply
        (((continuous_circleMap 0 R).comp continuous_snd).sub continuous_const).continuousOn)
  have hSwap := interval_integral_swap zero_le_one Real.two_pi_pos.le hBc
  have hEq : CauchyProjection.projection R f z - f z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∫ t : ℝ in (0 : ℝ)..1, ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ := by
    rw [projection_sub_eq_angular_integral
      (hf.continuousOn.mono (sphere_subset_closedBall.trans hball)) hz, hSwap]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [← radial_fundamental hU hf hball hzc θ]
    exact (intervalIntegral.integral_smul _ _).symm
  have hinner (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ‖ ≤ 4 * Real.pi * R * ε := by
    have hBi : IntervalIntegrable (B t) volume 0 (2 * Real.pi) :=
      (hBc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => ⟨⟨ht.1.le, ht.2⟩, hθ⟩)).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hTc : Continuous (T t) := by
      apply continuous_iff_continuousOn_univ.mpr
      exact (hL.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨⟨ht.1.le, ht.2⟩, mem_univ θ⟩)).clm_apply
          ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    have hTi : IntervalIntegrable (T t) volume 0 (2 * Real.pi) :=
      hTc.intervalIntegrable _ _
    have hTzero : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), T t θ) = 0 :=
      tangential_integral_eq_zero hU hf hball hzc ht
    have hpoint (θ : ℝ) : ‖B t θ - T t θ‖ ≤ 2 * R * ε := by
      have h := norm_real_linear_error_le (fderiv ℝ f (sweep z R t θ))
        (u := circleMap 0 R θ * I) (circle_sub_ne_zero hz θ)
        (hbar _ (segment_mem_closedBall hzc t ⟨ht.1.le, ht.2⟩ θ))
      simpa only [B, T, boundaryKernel, norm_mul, norm_I, mul_one,
        norm_circleMap_zero, abs_of_nonneg hR] using h
    calc
      ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ‖ =
          ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ - T t θ‖ := by
        rw [intervalIntegral.integral_sub hBi hTi, hTzero, sub_zero]
      _ ≤ (2 * R * ε) * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hpoint θ)
      _ = 4 * Real.pi * R * ε := by
        rw [sub_zero, abs_of_pos Real.two_pi_pos]
        ring
  have houter : ‖∫ t : ℝ in (0 : ℝ)..1,
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ‖ ≤ 4 * Real.pi * R * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 4 * Real.pi * R * ε)
      (f := fun t => ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ)
      (fun t ht => hinner t (by simpa only [uIoc_of_le zero_le_one] using ht))
    simpa using h
  rw [hEq, norm_smul]
  have hnorm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_mul, Real.pi_pos.le]
  rw [hnorm]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ t : ℝ in (0 : ℝ)..1,
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), B t θ‖ ≤
        (2 * Real.pi)⁻¹ * (4 * Real.pi * R * ε) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 2 * R * ε := by
      field_simp [Real.pi_ne_zero]
      ring

/-- The interior estimate with the input minus its holomorphic projection. -/
theorem norm_sub_projection_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ}
    (hball : closedBall (0 : ℂ) R ⊆ U)
    (hbar : ∀ w ∈ closedBall (0 : ℂ) R,
      ‖CauchyProjectionError.barDerivative f w‖ ≤ ε)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖f z - CauchyProjection.projection R f z‖ ≤ 2 * R * ε := by
  rw [norm_sub_rev]
  exact norm_projection_sub_le hU hf hball hbar hz

/-- The outer-radius `2R` projection approximates the input on the entire
closed inner disk, with the explicit error `4Rε`. -/
theorem norm_projection_two_mul_sub_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ} (hR : 0 < R)
    (hball : closedBall (0 : ℂ) (2 * R) ⊆ U)
    (hbar : ∀ w ∈ closedBall (0 : ℂ) (2 * R),
      ‖CauchyProjectionError.barDerivative f w‖ ≤ ε)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖CauchyProjection.projection (2 * R) f z - f z‖ ≤ 4 * R * ε := by
  have hz' : z ∈ ball (0 : ℂ) (2 * R) := by
    rw [mem_ball, dist_zero_right]
    linarith
  calc
    ‖CauchyProjection.projection (2 * R) f z - f z‖ ≤ 2 * (2 * R) * ε :=
      norm_projection_sub_le hU hf hball hbar hz'
    _ = 4 * R * ε := by ring

/-- The literal Cauchy projection is a holomorphic approximant with the
uniform interior error derived from the antiholomorphic derivative. -/
theorem differentiableOn_projection_and_bound {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ} (hR : 0 < R)
    (hball : closedBall (0 : ℂ) R ⊆ U)
    (hbar : ∀ w ∈ closedBall (0 : ℂ) R,
      ‖CauchyProjectionError.barDerivative f w‖ ≤ ε) :
    DifferentiableOn ℂ (CauchyProjection.projection R f) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, ‖CauchyProjection.projection R f z - f z‖ ≤ 2 * R * ε := by
  exact ⟨CauchyProjection.differentiableOn_projection_of_continuousOn hR
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hball)),
    fun _ hz => norm_projection_sub_le hU hf hball hbar hz⟩

end
end SedenionicHopf.CauchyInteriorError
