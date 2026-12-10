import SedenionicHopf.CauchyGreenFTC
import SedenionicHopf.CauchyGreenRegularity

/-!
# An actual right inverse for one-variable antiholomorphic differentiation

The operator is the explicit pair of compact interval integrals in
`CauchyGreenRegularity.primitive`. Its derivative is computed under both
integrals and evaluated by the radial and tangential fundamental theorems.
-/

namespace SedenionicHopf.CauchyGreenInverse

open Complex Metric Set MeasureTheory
open scoped ContDiff Topology
open CauchyGreenKernel CauchyGreenRegularity CompactParameterIntegral
  CompactDolbeaultIntegral DolbeaultDerivative

noncomputable section

private def radialDomain (R θ : ℝ) (U : Set ℂ) : Set (ℂ × ℝ) :=
  {p | circleMap 0 R θ - p.1 ≠ 0 ∧ sweep p.1 R p.2 θ ∈ U}

private theorem contDiff_sample (R θ : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun p : ℂ × ℝ => sweep p.1 R p.2 θ) := by
  unfold sweep
  fun_prop

private theorem isOpen_radialDomain {U : Set ℂ} (hU : IsOpen U) (R θ : ℝ) :
    IsOpen (radialDomain R θ U) :=
  ((isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).preimage
    (continuous_const.sub continuous_fst)).inter
      (hU.preimage (contDiff_sample R θ 0).continuous)

private theorem contDiffOn_integrand {U : Set ℂ} {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) (R θ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => kernel R p.1 θ * α (sweep p.1 R p.2 θ))
      (radialDomain R θ U) := by
  have hk : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => kernel R p.1 θ) (radialDomain R θ U) :=
    (contDiffOn_kernelAt ∞).comp
      (contDiff_const.prodMk contDiff_fst).contDiffOn (fun p hp => hp.1)
  exact hk.mul (hα.comp (contDiff_sample R θ ∞).contDiffOn (fun p hp => hp.2))

private theorem radialDomain_subset {U : Set ℂ} {R : ℝ}
    (hsub : closedBall (0 : ℂ) R ⊆ U) (θ : ℝ) :
    ball (0 : ℂ) R ×ˢ Icc (0 : ℝ) 1 ⊆ radialDomain R θ U := by
  intro p hp
  exact ⟨circle_sub_ne_zero hp.1 θ,
    hsub (sweep_mem_closedBall (ball_subset_closedBall hp.1) hp.2 θ)⟩

/-- Antiholomorphic differentiation of the actual inner radial integral
with respect to its evaluation point. -/
theorem dbar_inner {U : Set ℂ} (hU : IsOpen U) {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) {R : ℝ} (hsub : closedBall (0 : ℂ) R ⊆ U)
    {z : ℂ} (hz : z ∈ ball 0 R) (θ : ℝ) :
    dbar (fun w => CauchyGreenRegularity.inner R α w θ) z 1 =
      ∫ t : ℝ in (0 : ℝ)..1,
        dbar (fun w => kernel R w θ * α (sweep w R t θ)) z 1 := by
  exact dbar_intervalIntegral (V := ℂ) (E := ℂ)
    (U := ball (0 : ℂ) R) (Ω := radialDomain R θ U) (a := 0) (b := 1)
    isOpen_ball (isOpen_radialDomain hU R θ) zero_le_one
    ((contDiffOn_integrand hα R θ).of_le (by simp))
    (radialDomain_subset hsub θ) hz 1

/-- The literal Cauchy--Green operator is a right inverse of the actual
antiholomorphic derivative on the interior of its integration disk. -/
theorem dbar_primitive {U : Set ℂ} (hU : IsOpen U) {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) {R : ℝ} (hsub : closedBall (0 : ℂ) R ⊆ U)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    dbar (primitive R α) z 1 = α z := by
  have hi : ContDiffOn ℝ 1 (fun p : ℂ × ℝ => CauchyGreenRegularity.inner R α p.1 p.2)
      (ball (0 : ℂ) R ×ˢ univ) := (contDiffOn_inner hU hα hsub).of_le (by simp)
  have hs : ball (0 : ℂ) R ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆
      ball (0 : ℂ) R ×ˢ univ := fun p hp => ⟨hp.1, mem_univ p.2⟩
  have hD : DifferentiableAt ℝ (fun w =>
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), CauchyGreenRegularity.inner R α w θ) z :=
    (hasFDerivAt_intervalIntegral (V := ℂ) (E := ℂ)
      (U := ball (0 : ℂ) R) (Ω := ball (0 : ℂ) R ×ˢ univ)
      (a := 0) (b := 2 * Real.pi) isOpen_ball (isOpen_ball.prod isOpen_univ)
      Real.two_pi_pos.le hi hs hz).differentiableAt
  unfold primitive
  have hp := dbar_smul (differentiableAt_const (-(Real.pi : ℂ)⁻¹)) hD (1 : ℂ)
  simp only [smul_eq_mul, dbar_eq_zero_of_differentiableAt
    (differentiableAt_const (-(Real.pi : ℂ)⁻¹)) (1 : ℂ),
    zero_mul, add_zero] at hp
  rw [hp, dbar_intervalIntegral (V := ℂ) (E := ℂ)
    (U := ball (0 : ℂ) R) (Ω := ball (0 : ℂ) R ×ˢ univ)
    (a := 0) (b := 2 * Real.pi) isOpen_ball (isOpen_ball.prod isOpen_univ)
    Real.two_pi_pos.le hi hs hz 1]
  have he : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      dbar (fun w => CauchyGreenRegularity.inner R α w θ) z 1) =
      -(Real.pi : ℂ) * α z := by
    simp_rw [dbar_inner hU hα hsub hz]
    exact CauchyGreenFTC.integral_dbar_integrand hU (hα.of_le (by simp)) hsub hz
  rw [he]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The same actual inverse identity in the one-variable Wirtinger
notation used by the earlier Cauchy-projection estimates. -/
theorem barDerivative_primitive {U : Set ℂ} (hU : IsOpen U) {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) {R : ℝ} (hsub : closedBall (0 : ℂ) R ⊆ U)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    CauchyProjectionError.barDerivative (primitive R α) z = α z := by
  simpa only [CauchyProjectionError.barDerivative, dbar_apply, smul_eq_mul, mul_one] using
    dbar_primitive hU hα hsub hz

end
end SedenionicHopf.CauchyGreenInverse
