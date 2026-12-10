import SedenionicHopf.CauchyGreenKernel

/-!
# Smoothness of the actual Cauchy--Green operator

The operator is a pair of ordinary compact interval integrals. Its
radial form has no singularity for an interior evaluation point. Joint
smoothness, including all additional parameters, follows from the actual
compact-integral differentiation theorem.
-/

namespace SedenionicHopf.CauchyGreenRegularity

open Complex Set Metric MeasureTheory
open scoped ComplexConjugate ContDiff Topology
open CauchyGreenKernel CompactParameterIntegral

attribute [local fun_prop] contDiff_circleMap

noncomputable section

/-- The inner radial integral at a fixed boundary angle. -/
def inner (R : ℝ) (α : ℂ → ℂ) (z : ℂ) (θ : ℝ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, kernel R z θ * α (sweep z R t θ)

/-- A nonsingular radial representation of the actual Cauchy--Green
solution operator on the interior of a fixed disk. -/
def primitive (R : ℝ) (α : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-(Real.pi : ℂ)⁻¹) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), inner R α z θ

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def sample (R : ℝ) (p : ((V × ℂ) × ℝ) × ℝ) : V × ℂ :=
  (p.1.1.1, sweep p.1.1.2 R p.2 p.1.2)

private def pair (R : ℝ) (p : ((V × ℂ) × ℝ) × ℝ) : ℂ × ℂ :=
  (circleMap 0 R p.1.2, p.1.1.2)

private theorem contDiff_sample (R : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (sample (V := V) R) := by
  unfold sample sweep
  fun_prop

private theorem contDiff_pair (R : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (pair (V := V) R) := by
  unfold pair
  fun_prop

private def integrationDomain (R : ℝ) (W : Set (V × ℂ)) : Set (((V × ℂ) × ℝ) × ℝ) :=
  {p | circleMap 0 R p.1.2 - p.1.1.2 ≠ 0 ∧ sample R p ∈ W}

private theorem isOpen_integrationDomain {R : ℝ} {W : Set (V × ℂ)} (hW : IsOpen W) :
    IsOpen (integrationDomain R W) := by
  have hq : Continuous (fun p : ((V × ℂ) × ℝ) × ℝ =>
      circleMap 0 R p.1.2 - p.1.1.2) := by fun_prop
  exact ((isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).preimage hq).inter
    (hW.preimage (contDiff_sample R 0).continuous)

private theorem contDiffOn_integrand {R : ℝ} {W : Set (V × ℂ)}
    {F : V × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F W) :
    ContDiffOn ℝ ∞ (fun p : ((V × ℂ) × ℝ) × ℝ =>
      kernel R p.1.1.2 p.1.2 * F (sample R p)) (integrationDomain R W) := by
  have hk : ContDiffOn ℝ ∞ (fun p : ((V × ℂ) × ℝ) × ℝ =>
      kernel R p.1.1.2 p.1.2) (integrationDomain R W) := by
    exact (contDiffOn_kernelAt ∞).comp (contDiff_pair R ∞).contDiffOn
      (fun p hp => hp.1)
  exact hk.mul (hF.comp (contDiff_sample R ∞).contDiffOn (fun p hp => hp.2))

variable [FiniteDimensional ℝ V]

/-- Smoothness of the radial integral jointly in the source parameters,
the evaluation point, and the boundary angle. -/
theorem contDiffOn_inner_joint {U : Set V} {W : Set (V × ℂ)}
    (hU : IsOpen U) (hW : IsOpen W) {R : ℝ} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W) :
    ContDiffOn ℝ ∞
      (fun p : (V × ℂ) × ℝ => inner R (fun ζ => F (p.1.1, ζ)) p.1.2 p.2)
      ((U ×ˢ ball (0 : ℂ) R) ×ˢ univ) := by
  have hmap : (((U ×ˢ ball (0 : ℂ) R) ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) ⊆
      integrationDomain R W := by
    intro p hp
    refine ⟨circle_sub_ne_zero hp.1.1.2 p.1.2, ?_⟩
    exact hsub ⟨hp.1.1.1, sweep_mem_closedBall (ball_subset_closedBall hp.1.1.2) hp.2 p.1.2⟩
  have hi := contDiffOn_infty_intervalIntegral
    (V := (V × ℂ) × ℝ) (E := ℂ)
    (U := (U ×ˢ ball (0 : ℂ) R) ×ˢ univ) (Ω := integrationDomain R W)
    (a := 0) (b := 1)
    (F := fun p : ((V × ℂ) × ℝ) × ℝ =>
      kernel R p.1.1.2 p.1.2 * F (sample R p))
    ((hU.prod isOpen_ball).prod isOpen_univ) (isOpen_integrationDomain hW)
    zero_le_one (contDiffOn_integrand hF) hmap
  simpa only [inner, sample] using hi

/-- The actual solution operator preserves joint real smoothness in
all additional parameters. -/
theorem contDiffOn_primitive_joint {U : Set V} {W : Set (V × ℂ)}
    (hU : IsOpen U) (hW : IsOpen W) {R : ℝ} {F : V × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F W) (hsub : U ×ˢ closedBall (0 : ℂ) R ⊆ W) :
    ContDiffOn ℝ ∞ (fun p : V × ℂ => primitive R (fun ζ => F (p.1, ζ)) p.2)
      (U ×ˢ ball (0 : ℂ) R) := by
  have hi := contDiffOn_infty_intervalIntegral
    (V := V × ℂ) (E := ℂ)
    (U := U ×ˢ ball (0 : ℂ) R) (Ω := (U ×ˢ ball (0 : ℂ) R) ×ˢ univ)
    (a := 0) (b := 2 * Real.pi)
    (F := fun p : (V × ℂ) × ℝ => inner R (fun ζ => F (p.1.1, ζ)) p.1.2 p.2)
    (hU.prod isOpen_ball) ((hU.prod isOpen_ball).prod isOpen_univ)
    Real.two_pi_pos.le (contDiffOn_inner_joint hU hW hF hsub)
    (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  simpa only [primitive] using (contDiffOn_const.mul hi :
    ContDiffOn ℝ ∞ (fun p : V × ℂ => (-(Real.pi : ℂ)⁻¹) *
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), inner R (fun ζ => F (p.1, ζ)) p.2 θ)
      (U ×ˢ ball (0 : ℂ) R))

/-- The unparameterized radial integral is jointly smooth in its
evaluation point and angle. -/
theorem contDiffOn_inner {U : Set ℂ} (hU : IsOpen U) {R : ℝ} {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) (hsub : closedBall (0 : ℂ) R ⊆ U) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => inner R α p.1 p.2)
      (ball (0 : ℂ) R ×ˢ univ) := by
  have hinput : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => α p.2) (univ ×ˢ U) :=
    hα.comp (contDiff_snd.contDiffOn : ContDiffOn ℝ ∞ (Prod.snd : ℝ × ℂ → ℂ)
      (univ ×ˢ U)) (fun p hp => hp.2)
  have hi := contDiffOn_inner_joint (V := ℝ) (U := univ) (W := univ ×ˢ U) (R := R)
    isOpen_univ (isOpen_univ.prod hU)
    (F := fun p : ℝ × ℂ => α p.2)
    hinput
    (fun p hp => ⟨mem_univ p.1, hsub hp.2⟩)
  have hm : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => (((0 : ℝ), p.1), p.2))
      (ball (0 : ℂ) R ×ˢ univ) := by fun_prop
  simpa only using hi.comp hm (fun p hp => ⟨⟨mem_univ 0, hp.1⟩, hp.2⟩)

/-- The actual Cauchy--Green primitive is smooth throughout the disk. -/
theorem contDiffOn_primitive {U : Set ℂ} (hU : IsOpen U) {R : ℝ} {α : ℂ → ℂ}
    (hα : ContDiffOn ℝ ∞ α U) (hsub : closedBall (0 : ℂ) R ⊆ U) :
    ContDiffOn ℝ ∞ (primitive R α) (ball (0 : ℂ) R) := by
  have hi := contDiffOn_infty_intervalIntegral
    (V := ℂ) (E := ℂ) (U := ball (0 : ℂ) R) (Ω := ball (0 : ℂ) R ×ˢ univ)
    (a := 0) (b := 2 * Real.pi)
    (F := fun p : ℂ × ℝ => inner R α p.1 p.2) isOpen_ball
    (isOpen_ball.prod isOpen_univ) Real.two_pi_pos.le
    (contDiffOn_inner hU hα hsub) (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  simpa only [primitive] using (contDiffOn_const.mul hi :
    ContDiffOn ℝ ∞ (fun z : ℂ => (-(Real.pi : ℂ)⁻¹) *
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), inner R α z θ) (ball (0 : ℂ) R))

end
end SedenionicHopf.CauchyGreenRegularity
