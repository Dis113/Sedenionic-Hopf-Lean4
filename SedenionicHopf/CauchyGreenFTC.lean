import SedenionicHopf.CauchyGreenKernel

/-!
# The fundamental theorem behind the radial Cauchy--Green operator

The antiholomorphic derivative of its nonsingular integrand is the sum
of a radial derivative and a tangential derivative. The latter has zero
integral by periodicity; the former evaluates at the centre of contraction.
All the integrals and derivatives in this identity are the actual ones.
-/

namespace SedenionicHopf.CauchyGreenFTC

open Complex Metric Set MeasureTheory Filter
open scoped Real Topology Interval ComplexConjugate
open CauchyGreenKernel DolbeaultDerivative

noncomputable section

private def coefficient (R : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  circleMap 0 R θ / (2 * (circleMap 0 R θ - z))

private def radial (R : ℝ) (α : ℂ → ℂ) (z : ℂ) (t θ : ℝ) : ℂ :=
  coefficient R z θ * ((1 - t) •
    fderiv ℝ α (sweep z R t θ) (circleMap 0 R θ - z) - α (sweep z R t θ))

private def angular (R : ℝ) (α : ℂ → ℂ) (z : ℂ) (t θ : ℝ) : ℂ :=
  (1 - t) • (I / 2 * fderiv ℝ α (sweep z R t θ) (circleMap 0 R θ * I))

private theorem continuous_coefficient {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) :
    Continuous (coefficient R z) := by
  exact (continuous_circleMap 0 R).div
    (continuous_const.mul ((continuous_circleMap 0 R).sub continuous_const))
    (fun θ => mul_ne_zero (by norm_num) (circle_sub_ne_zero hz θ))

private theorem continuous_sweep (z : ℂ) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ => sweep z R p.1 p.2) := by
  unfold sweep
  fun_prop

private theorem continuousOn_swept_fderiv {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ α (sweep z R p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  exact (hα.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp
    (continuous_sweep z R).continuousOn
      (fun p hp => hsub (sweep_mem_closedBall hz hp.1 p.2))

private theorem continuousOn_radial {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ ball 0 R) :
    ContinuousOn (fun p : ℝ × ℝ => radial R α z p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hL := continuousOn_swept_fderiv hU hα hsub (ball_subset_closedBall hz)
  have hq : Continuous (fun p : ℝ × ℝ => circleMap 0 R p.2 - z) := by fun_prop
  have hv : ContinuousOn (fun p : ℝ × ℝ => α (sweep z R p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hα.continuousOn.comp (continuous_sweep z R).continuousOn
      (fun p hp => hsub (sweep_mem_closedBall (ball_subset_closedBall hz) hp.1 p.2))
  exact ((continuous_coefficient hz).comp continuous_snd).continuousOn.mul
    (((continuous_const.sub continuous_fst).continuousOn.smul
      (hL.clm_apply hq.continuousOn)).sub hv)

private theorem continuousOn_angular {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ContinuousOn (fun p : ℝ × ℝ => angular R α z p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hL := continuousOn_swept_fderiv hU hα hsub hz
  have hζ : Continuous (fun p : ℝ × ℝ => circleMap 0 R p.2 * I) := by fun_prop
  exact (continuous_const.sub continuous_fst).continuousOn.smul
    (continuousOn_const.mul (hL.clm_apply hζ.continuousOn))

private theorem derivative_decomposition {α : ℂ → ℂ} {R t θ : ℝ} {z : ℂ}
    (hz : z ∈ ball 0 R) (hα : DifferentiableAt ℝ α (sweep z R t θ)) :
    dbar (fun w => kernel R w θ * α (sweep w R t θ)) z 1 =
      radial R α z t θ + angular R α z t θ := by
  rw [dbar_integrand (circle_sub_ne_zero hz θ) hα]
  have hi := radial_tangential_identity (fderiv ℝ α (sweep z R t θ))
    (ζ := circleMap 0 R θ) (circle_sub_ne_zero hz θ)
  simp only [radial, angular, coefficient, kernel, kernelAt, dbar_apply,
    smul_eq_mul, Complex.real_smul, mul_one]
  rw [mul_comm I (circleMap 0 R θ)] at hi
  linear_combination ((1 - t : ℝ) : ℂ) * hi

private theorem radial_fundamental {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ ball 0 R) (θ : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, radial R α z t θ) =
      -(coefficient R z θ * α z) := by
  have hc : ContinuousOn (fun t : ℝ => radial R α z t θ) (Icc (0 : ℝ) 1) := by
    exact (continuousOn_radial hU hα hsub hz).comp
      (f := fun t : ℝ => (t, θ))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ θ⟩)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (1 - t) • (coefficient R z θ * α (sweep z R t θ)))
    (f' := fun t => radial R α z t θ)
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      have hd := ((hα.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hsub (sweep_mem_closedBall (ball_subset_closedBall hz) ht' θ)))).hasFDerivAt
      have hs : HasDerivAt (fun t : ℝ => sweep z R t θ) (circleMap 0 R θ - z) t := by
        simpa only [sweep, one_smul] using
          (((hasDerivAt_id t).smul_const (circleMap 0 R θ - z)).const_add z)
      convert ((hasDerivAt_id t).const_sub 1).smul
        ((hd.comp_hasDerivAt t hs).const_mul (coefficient R z θ)) using 1
      simp only [radial, Complex.real_smul, Function.comp_def, id_eq,
        Complex.ofReal_neg, Complex.ofReal_one]
      ring)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simpa [sweep] using hFTC

private theorem tangential_integral_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ closedBall 0 R)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ α (sweep z R t θ) (circleMap 0 R θ * I)) = 0 := by
  have hc : Continuous (fun θ : ℝ => circleMap 0 R θ * I) := by fun_prop
  have hL : Continuous (fun θ : ℝ => fderiv ℝ α (sweep z R t θ)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact (continuousOn_swept_fderiv hU hα hsub hz).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ => ⟨⟨ht.1.le, ht.2⟩, mem_univ θ⟩)
  have hi : IntervalIntegrable (fun θ : ℝ =>
      fderiv ℝ α (sweep z R t θ) (circleMap 0 R θ * I)) volume 0 (2 * Real.pi) :=
    (hL.clm_apply hc).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ => α (sweep z R t θ))
    (f' := fun θ : ℝ => t • fderiv ℝ α (sweep z R t θ) (circleMap 0 R θ * I))
    (fun θ _ => by
      convert ((hα.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hsub (sweep_mem_closedBall hz ⟨ht.1.le, ht.2⟩ θ)))).hasFDerivAt.comp_hasDerivAt θ
          ((((hasDerivAt_circleMap 0 R θ).sub_const z).const_smul t).const_add z) using 1
      simp only [map_smul, sweep])
    (hi.smul t)
  rw [intervalIntegral.integral_smul] at hFTC
  have hperiod : circleMap (0 : ℂ) R (2 * Real.pi) = circleMap 0 R 0 := by
    simpa using periodic_circleMap 0 R 0
  simp only [sweep, hperiod, sub_self] at hFTC
  exact (smul_eq_zero.mp hFTC).resolve_left (ne_of_gt ht.1)

private theorem interval_integral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℂ}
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

private theorem integral_coefficient {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), coefficient R z θ) = (Real.pi : ℂ) := by
  have hi := circleIntegral.integral_sub_inv_of_mem_ball hz
  have he : (∮ ζ in C(0, R), (ζ - z)⁻¹) =
      (2 * I) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), coefficient R z θ := by
    rw [← intervalIntegral.integral_const_mul]
    unfold circleIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [deriv_circleMap, smul_eq_mul, coefficient]
    field_simp [circle_sub_ne_zero hz θ]
    ring
  rw [he] at hi
  apply (mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp))
  rw [hi]
  ring

/-- The double integral of the actual antiholomorphic derivative of
the radial Cauchy--Green integrand equals `-π` times its input at `z`. -/
theorem integral_dbar_integrand {U : Set ℂ} (hU : IsOpen U)
    {α : ℂ → ℂ} (hα : ContDiffOn ℝ 1 α U) {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) {z : ℂ} (hz : z ∈ ball 0 R) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ in (0 : ℝ)..1,
      dbar (fun w => kernel R w θ * α (sweep w R t θ)) z 1) =
      -(Real.pi : ℂ) * α z := by
  have hr := continuousOn_radial hU hα hsub hz
  have ha := continuousOn_angular hU hα hsub (ball_subset_closedBall hz)
  have hint (θ : ℝ) :
      (∫ t : ℝ in (0 : ℝ)..1,
        dbar (fun w => kernel R w θ * α (sweep w R t θ)) z 1) =
        -(coefficient R z θ * α z) + ∫ t : ℝ in (0 : ℝ)..1, angular R α z t θ := by
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..1, (radial R α z t θ + angular R α z t θ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
        exact derivative_decomposition hz ((hα.differentiableOn (by norm_num)).differentiableAt
          (hU.mem_nhds (hsub (sweep_mem_closedBall (ball_subset_closedBall hz) ht' θ))))
      _ = _ := by
        have hri : IntervalIntegrable (fun t => radial R α z t θ) volume 0 1 :=
          (hr.comp (f := fun t : ℝ => (t, θ)) (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, mem_univ θ⟩)).intervalIntegrable_of_Icc zero_le_one
        have hai : IntervalIntegrable (fun t => angular R α z t θ) volume 0 1 :=
          (ha.comp (f := fun t : ℝ => (t, θ)) (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, mem_univ θ⟩)).intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_add hri hai,
          radial_fundamental hU hα hsub hz θ]
  have hangular : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      ∫ t : ℝ in (0 : ℝ)..1, angular R α z t θ) = 0 := by
    rw [← interval_integral_swap zero_le_one Real.two_pi_pos.le
      (ha.mono (prod_mono subset_rfl (subset_univ _)))]
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..1, (0 : ℂ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t ht
        have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
        simp only [angular, intervalIntegral.integral_smul, intervalIntegral.integral_const_mul,
          tangential_integral_eq_zero hU hα hsub (ball_subset_closedBall hz) ht',
          mul_zero, smul_zero]
      _ = 0 := by simp
  have ha' : ContinuousOn (fun p : ℝ × ℝ => angular R α z p.2 p.1)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    ha.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  have hA : Continuous (fun θ : ℝ => ∫ t : ℝ in (0 : ℝ)..1, angular R α z t θ) :=
    continuous_iff_continuousOn_univ.mpr
      (CompactParameterIntegral.continuousOn_intervalIntegral zero_le_one ha')
  simp_rw [hint]
  rw [intervalIntegral.integral_add
    (((continuous_coefficient hz).mul continuous_const).neg.intervalIntegrable _ _)
    (hA.intervalIntegrable _ _), hangular, add_zero,
    intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_coefficient hz]
  ring

end
end SedenionicHopf.CauchyGreenFTC
