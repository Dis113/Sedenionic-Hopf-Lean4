import SedenionicHopf.UniformProjectiveRadius
import SedenionicHopf.FiniteDimensionalHolomorphic
import SedenionicHopf.AnalyticMetricDeficitBasic

/-!
# Intrinsic metric and normalized energy deficit of a projective map

The definitions use an actual normalized projection in a chart centered at
the point under consideration.  Equality with every local holomorphic lift
is proved, so mean deficit hypotheses require no supplied global lift.
-/

namespace SedenionicHopf.ProjectiveMetric

open Complex Set Metric Filter
open scoped Topology
open UniformProjectiveChart DirectionalFubiniStudy HermitianTraceBound

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Choose a unit vector of an actual projective line. -/
def unitVector (p : Projectivization ℂ E) : E :=
  (exists_unit_vector_in_line p).choose

@[simp]
theorem norm_unitVector (p : Projectivization ℂ E) : ‖unitVector p‖ = 1 :=
  (exists_unit_vector_in_line p).choose_spec.1

theorem unitVector_mem (p : Projectivization ℂ E) : unitVector p ∈ p.submodule :=
  (exists_unit_vector_in_line p).choose_spec.2

/-- The literal normalized projection into the affine chart at `f x`. -/
def canonicalLift (f : V → Projectivization ℂ E) (x : V) (y : V) : E :=
  normalizedProjection (f y) (unitVector (f x))

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
@[simp]
theorem canonicalLift_center (f : V → Projectivization ℂ E) (x : V) :
    canonicalLift f x x = unitVector (f x) :=
  normalizedProjection_center (norm_unitVector _) (unitVector_mem _)

/-- The canonical normalized projection is a genuine nonzero holomorphic
lift on a neighborhood, derived only from the original local lift condition. -/
theorem exists_canonicalLift_neighborhood {f : V → Projectivization ℂ E} {x : V}
    (h : ProjectiveHolomorphic.HasHolomorphicLiftAt f x) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      DifferentiableOn ℂ (canonicalLift f x) U ∧
      ∃ h0 : ∀ y ∈ U, canonicalLift f x y ≠ 0,
        ∀ y (hy : y ∈ U), Projectivization.mk ℂ (canonicalLift f x y) (h0 y hy) = f y := by
  obtain ⟨U, hU, hx, F, hF, hF0, hrep⟩ := h
  let e : E := unitVector (f x)
  have he : ‖e‖ = 1 := norm_unitVector _
  have heline : e ∈ (f x).submodule := unitVector_mem _
  have hL0 : @inner ℂ E _ e (F x) ≠ 0 := by
    apply inner_ne_zero_of_projection (hF0 x hx)
    rw [hrep x hx, (lineProjection_apply_eq_self_iff _ _).mpr heline]
    simp [inner_self_eq_norm_sq_to_K, he]
  have hcont : ContinuousAt (fun y => @inner ℂ E _ e (F y)) x :=
    (innerSL ℂ e).continuous.continuousAt.comp
      ((hF.differentiableAt (hU.mem_nhds hx)).continuousAt)
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ @inner ℂ E _ e (F y) ≠ 0 := by
    filter_upwards [hU.mem_nhds hx, hcont.eventually_ne hL0] with y hy hy0
    exact ⟨hy, hy0⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hsub : ball x r ⊆ U := fun y hy => (hball y hy).1
  let N : V → E := fun y => (@inner ℂ E _ e (F y))⁻¹ • F y
  have hN : DifferentiableOn ℂ N (ball x r) :=
    (((innerSL ℂ e).differentiable.comp_differentiableOn (hF.mono hsub)).inv
      (fun y hy => (hball y hy).2)).smul (hF.mono hsub)
  have heq : ∀ y ∈ ball x r, canonicalLift f x y = N y := by
    intro y hy
    change normalizedProjection (f y) e = _
    rw [← hrep y (hsub hy)]
    exact normalizedProjection_mk (hF0 y (hsub hy)) (hball y hy).2
  have h0 : ∀ y ∈ ball x r, canonicalLift f x y ≠ 0 := by
    intro y hy
    rw [heq y hy]
    exact smul_ne_zero (inv_ne_zero (hball y hy).2) (hF0 y (hsub hy))
  refine ⟨ball x r, isOpen_ball, by simpa using hr, hN.congr heq, h0, ?_⟩
  intro y hy
  calc
    Projectivization.mk ℂ (canonicalLift f x y) (h0 y hy) =
        Projectivization.mk ℂ (F y) (hF0 y (hsub hy)) := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨(@inner ℂ E _ e (F y))⁻¹, (heq y hy).symm⟩
    _ = f y := hrep y (hsub hy)

/-- The intrinsic directional metric, evaluated in the actual canonical chart. -/
def projectiveDirectionalMetric (f : V → Projectivization ℂ E) (x u : V) : ℝ :=
  directionalMetric (canonicalLift f x) x u

variable [CompleteSpace E]

/-- Every genuine local holomorphic representative computes the same
intrinsic directional metric. -/
theorem projectiveDirectionalMetric_eq_of_lift
    {f : V → Projectivization ℂ E} {U : Set V} {F : V → E}
    (hU : IsOpen U) {x : V} (hx : x ∈ U) (hF : DifferentiableOn ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) (u : V) :
    projectiveDirectionalMetric f x u = directionalMetric F x u := by
  obtain ⟨W, hW, hxW, hG, hG0, hGrep⟩ :=
    exists_canonicalLift_neighborhood ⟨U, hU, hx, F, hF, h0, hrep⟩
  exact directionalMetric_eq_of_projectivization_eq (hW.inter hU)
    (hG.mono inter_subset_left) (hF.mono inter_subset_right)
    (fun y hy => hG0 y hy.1) (fun y hy => h0 y hy.2)
    (fun y hy => (hGrep y hy.1).trans (hrep y hy.2).symm) ⟨hxW, hx⟩ u

/-- Actual local contractivity can be checked in any nonzero holomorphic lift. -/
theorem hasContractiveMetricAt_iff_of_lift
    {f : V → Projectivization ℂ E} {U : Set V} {F : V → E}
    (hU : IsOpen U) {x : V} (hx : x ∈ U) (hF : DifferentiableOn ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) :
    HasContractiveMetricAt f x ↔ ∀ u, directionalMetric F x u ≤ ‖u‖ ^ 2 := by
  constructor
  · rintro ⟨W, hW, hxW, G, hG, hG0, hGrep, hcontract⟩ u
    rw [← projectiveDirectionalMetric_eq_of_lift hU hx hF h0 hrep,
      projectiveDirectionalMetric_eq_of_lift hW hxW hG hG0 hGrep]
    exact hcontract u
  · intro hcontract
    exact ⟨U, hU, hx, F, hF, h0, hrep, hcontract⟩

section Energy

variable {n : ℕ}

/-- The intrinsic normalized energy deficit of the actual projective map.
Its definition does not require or choose a global homogeneous lift. -/
def projectiveDeficit (f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ E)
    (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  1 - energyDensity (canonicalLift f x) x

/-- The intrinsic deficit agrees with the literal normalized metric trace
in every supplied local nonzero holomorphic representative. -/
theorem projectiveDeficit_eq_of_lift
    {f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ E}
    {U : Set (EuclideanSpace ℂ (Fin n))} {F : EuclideanSpace ℂ (Fin n) → E}
    (hU : IsOpen U) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ U)
    (hF : DifferentiableOn ℂ F U) (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) :
    projectiveDeficit f x = 1 - energyDensity F x := by
  unfold projectiveDeficit energyDensity
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  exact projectiveDirectionalMetric_eq_of_lift hU hx hF h0 hrep _

/-- Contractivity of the actual projective metric makes its normalized
energy deficit nonnegative. -/
theorem projectiveDeficit_nonneg
    {f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ E} {x : EuclideanSpace ℂ (Fin n)}
    (h : HasContractiveMetricAt f x) : 0 ≤ projectiveDeficit f x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep, hc⟩ := h
  rw [projectiveDeficit_eq_of_lift hU hx hF h0 hrep]
  apply sub_nonneg.mpr
  by_cases hn : n = 0
  · simp [energyDensity, hn]
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [energyDensity, div_le_one hnpos]
  calc
    (∑ j : Fin n, directionalMetric F x (EuclideanSpace.single j (1 : ℂ))) ≤
        ∑ _j : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [EuclideanSpace.norm_single, norm_one, one_pow] using
        hc (EuclideanSpace.single j (1 : ℂ))
    _ = n := by simp

/-- Local holomorphicity alone gives an actual real multivariate power
series for the intrinsic projective energy deficit. -/
theorem analyticAt_projectiveDeficit
    {f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ E} {x : EuclideanSpace ℂ (Fin n)}
    (h : ProjectiveHolomorphic.HasHolomorphicLiftAt f x) :
    AnalyticAt ℝ (projectiveDeficit f) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := h
  have ha := AnalyticMetricDeficit.analyticAt_energyDeficit
    (FiniteDimensionalHolomorphic.analyticAt_of_differentiableOn hU hF hx) (h0 x hx)
  apply ha.congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (projectiveDeficit_eq_of_lift hU hy hF h0 hrep).symm

/-- The intrinsic deficit is continuous for an actual locally holomorphic
projective map, before any global lift has been constructed. -/
theorem continuous_projectiveDeficit
    {f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ E}
    (h : ∀ x, ProjectiveHolomorphic.HasHolomorphicLiftAt f x) :
    Continuous (projectiveDeficit f) :=
  continuous_iff_continuousAt.mpr (fun x => (analyticAt_projectiveDeficit (h x)).continuousAt)

end Energy

end
end SedenionicHopf.ProjectiveMetric
