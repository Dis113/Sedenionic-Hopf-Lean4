import SedenionicHopf.CauchyGreenRegularity

/-!
# Actual parameter derivatives of the Cauchy--Green operator

Antiholomorphic differentiation in an independent parameter commutes with
both compact integrals defining the literal radial solution operator.
-/

namespace SedenionicHopf.CauchyGreenParameter

open Complex Set Metric MeasureTheory
open scoped ContDiff Topology
open CauchyGreenKernel CauchyGreenRegularity CompactParameterIntegral
  CompactDolbeaultIntegral DolbeaultDerivative

noncomputable section

theorem inner_congr {R : ℝ} {α β : ℂ → ℂ}
    (h : EqOn α β (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ closedBall 0 R)
    (θ : ℝ) : CauchyGreenRegularity.inner R α z θ = CauchyGreenRegularity.inner R β z θ := by
  unfold CauchyGreenRegularity.inner
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  change kernel R z θ * α (sweep z R t θ) = kernel R z θ * β (sweep z R t θ)
  rw [h (sweep_mem_closedBall hz ht' θ)]

/-- The literal operator uses only values on its fixed closed disk. -/
theorem primitive_congr {R : ℝ} {α β : ℂ → ℂ}
    (h : EqOn α β (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    primitive R α z = primitive R β z := by
  unfold primitive
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact inner_congr h hz θ

@[simp]
theorem primitive_zero (R : ℝ) (z : ℂ) : primitive R (fun _ => 0) z = 0 := by
  simp [primitive, CauchyGreenRegularity.inner]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

private def radialDomain (z : ℂ) (R θ : ℝ) (W : Set (V × ℂ)) : Set (V × ℝ) :=
  {p | (p.1, sweep z R p.2 θ) ∈ W}

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem contDiff_radialSample (z : ℂ) (R θ : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun p : V × ℝ => (p.1, sweep z R p.2 θ)) := by
  unfold sweep
  fun_prop

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem isOpen_radialDomain {W : Set (V × ℂ)} (hW : IsOpen W)
    (z : ℂ) (R θ : ℝ) : IsOpen (radialDomain z R θ W) :=
  hW.preimage (contDiff_radialSample z R θ 0).continuous

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem contDiffOn_radialIntegrand {W : Set (V × ℂ)} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (z : ℂ) (R θ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : V × ℝ => kernel R z θ * F (p.1, sweep z R p.2 θ))
      (radialDomain z R θ W) :=
  contDiffOn_const.mul
    (hF.comp (contDiff_radialSample z R θ ∞).contDiffOn (fun _ hp => hp))

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem radialDomain_subset {U : Set V} {W : Set (V × ℂ)} {R : ℝ}
    (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W) {z : ℂ} (hz : z ∈ ball 0 R) (θ : ℝ) :
    U ×ˢ Icc (0 : ℝ) 1 ⊆ radialDomain z R θ W := by
  intro p hp
  exact hsub ⟨hp.1, sweep_mem_closedBall (ball_subset_closedBall hz) hp.2 θ⟩

/-- Antiholomorphic differentiation in a source parameter commutes with
the actual radial integral. -/
theorem dbar_inner_parameter {U : Set V} {W : Set (V × ℂ)}
    (hU : IsOpen U) (hW : IsOpen W) {R : ℝ} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W)
    {x : V} (hx : x ∈ U) {z : ℂ} (hz : z ∈ ball 0 R) (θ : ℝ) (u : V) :
    dbar (fun y => CauchyGreenRegularity.inner R (fun ζ => F (y, ζ)) z θ) x u =
      CauchyGreenRegularity.inner R (fun ζ => dbar (fun y => F (y, ζ)) x u) z θ := by
  have hg : ContDiffOn ℝ 1
      (fun p : V × ℝ => kernel R z θ * F (p.1, sweep z R p.2 θ))
      (radialDomain z R θ W) := (contDiffOn_radialIntegrand hF z R θ).of_le (by simp)
  have hs := radialDomain_subset hsub hz θ
  unfold CauchyGreenRegularity.inner
  rw [dbar_intervalIntegral (V := V) (E := ℂ)
    (U := U) (Ω := radialDomain z R θ W) (a := 0) (b := 1)
    hU (isOpen_radialDomain hW z R θ) zero_le_one hg hs hx u]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hxt : (x, sweep z R t θ) ∈ W :=
    hsub ⟨hx, sweep_mem_closedBall (ball_subset_closedBall hz) ht' θ⟩
  have hd : DifferentiableAt ℝ (fun y => F (y, sweep z R t θ)) x :=
    ((hF.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hxt)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hp := dbar_smul (differentiableAt_const (kernel R z θ)) hd u
  simpa only [smul_eq_mul, dbar_eq_zero_of_differentiableAt (differentiableAt_const _) u,
    zero_mul, add_zero] using hp

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem contDiffOn_fixed_inner {U : Set V} {W : Set (V × ℂ)}
    (hU : IsOpen U) (hW : IsOpen W) {R : ℝ} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ContDiffOn ℝ ∞ (fun p : V × ℝ => CauchyGreenRegularity.inner R (fun ζ => F (p.1, ζ)) z p.2)
      (U ×ˢ univ) := by
  have hi : ContDiffOn ℝ ∞
      (fun p : (V × ℂ) × ℝ => CauchyGreenRegularity.inner R (fun ζ => F (p.1.1, ζ)) p.1.2 p.2)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ univ) :=
    contDiffOn_inner_joint (V := V) (U := U) (W := W) (R := R) (F := F)
    hU hW hF hsub
  have hm : ContDiffOn ℝ ∞ (fun p : V × ℝ => ((p.1, z), p.2)) (U ×ˢ univ) := by
    fun_prop
  simpa only using hi.comp (f := fun p : V × ℝ => ((p.1, z), p.2)) hm
    (fun p hp => ⟨⟨hp.1, hz⟩, hp.2⟩)

/-- The literal Cauchy--Green primitive commutes with antiholomorphic
differentiation in every independent finite dimensional complex parameter. -/
theorem dbar_primitive_parameter {U : Set V} {W : Set (V × ℂ)}
    (hU : IsOpen U) (hW : IsOpen W) {R : ℝ} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W)
    {x : V} (hx : x ∈ U) {z : ℂ} (hz : z ∈ ball 0 R) (u : V) :
    dbar (fun y => primitive R (fun ζ => F (y, ζ)) z) x u =
      primitive R (fun ζ => dbar (fun y => F (y, ζ)) x u) z := by
  have hinner : ContDiffOn ℝ 1
      (fun p : V × ℝ => CauchyGreenRegularity.inner R (fun ζ => F (p.1, ζ)) z p.2) (U ×ˢ univ) :=
    (contDiffOn_fixed_inner hU hW hF hsub hz).of_le (by simp)
  have hmaps : U ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ U ×ˢ univ :=
    fun p hp => ⟨hp.1, mem_univ p.2⟩
  have hD : DifferentiableAt ℝ
      (fun y => ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), CauchyGreenRegularity.inner R (fun ζ => F (y, ζ)) z θ) x :=
    (hasFDerivAt_intervalIntegral (V := V) (E := ℂ) (U := U) (Ω := U ×ˢ univ)
      (a := 0) (b := 2 * Real.pi) hU (hU.prod isOpen_univ) Real.two_pi_pos.le
      hinner hmaps hx).differentiableAt
  unfold primitive
  have hp := dbar_smul (differentiableAt_const (-(Real.pi : ℂ)⁻¹)) hD u
  simp only [smul_eq_mul, dbar_eq_zero_of_differentiableAt (differentiableAt_const _) u,
    zero_mul, add_zero] at hp
  rw [hp, dbar_intervalIntegral (V := V) (E := ℂ) (U := U) (Ω := U ×ˢ univ)
    (a := 0) (b := 2 * Real.pi) hU (hU.prod isOpen_univ) Real.two_pi_pos.le
    hinner hmaps hx u]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact dbar_inner_parameter hU hW hF hsub hx hz θ u

end
end SedenionicHopf.CauchyGreenParameter
