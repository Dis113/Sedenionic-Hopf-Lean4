import SedenionicHopf.DirectionalFubiniStudy

/-!
# Local holomorphic projective lifts and intrinsic flatness

Local holomorphicity is expressed by an actual nonvanishing homogeneous
lift on an open neighborhood.  It is equivalent to a lift in an affine
chart, normalized by a fixed complex continuous linear functional.  No
global frame or global homogeneous lift is assumed.

The flatness property uses the directional metric already identified with
the actual line Laplacian.  It is independent of which local holomorphic
lift is supplied.
-/

namespace SedenionicHopf.ProjectiveHolomorphic

open Filter Set Metric
open scoped Topology
open DirectionalFubiniStudy

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A vector normalized to one by a linear functional is nonzero. -/
theorem ne_zero_of_linear_eq_one {L : E →L[ℂ] ℂ} {v : E} (h : L v = 1) : v ≠ 0 := by
  intro hv
  simp [hv] at h

/-- An actual nonzero holomorphic homogeneous lift on some open neighborhood. -/
def HasHolomorphicLiftAt (f : V → Projectivization ℂ E) (x : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → E, DifferentiableOn ℂ F U ∧
      ∃ h0 : ∀ y ∈ U, F y ≠ 0,
        ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y

/-- The affine-chart version of a local holomorphic lift. Nonvanishing is
derived from the normalization, rather than supplied as an extra hypothesis. -/
def HasNormalizedHolomorphicLiftAt (f : V → Projectivization ℂ E) (x : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → E, DifferentiableOn ℂ F U ∧
      ∃ L : E →L[ℂ] ℂ, ∃ hL : ∀ y ∈ U, L (F y) = 1,
        ∀ y (hy : y ∈ U),
          Projectivization.mk ℂ (F y) (ne_zero_of_linear_eq_one (hL y hy)) = f y

/-- A local homogeneous lift can always be normalized in a fixed affine chart.
The normalizing functional is `innerSL ℂ (F x)`, and the lift is divided by
that functional after shrinking its domain. -/
theorem hasHolomorphicLiftAt_iff_normalized {f : V → Projectivization ℂ E} {x : V} :
    HasHolomorphicLiftAt f x ↔ HasNormalizedHolomorphicLiftAt f x := by
  constructor
  · rintro ⟨U, hU, hx, F, hF, h0, hrep⟩
    let L : E →L[ℂ] ℂ := innerSL ℂ (F x)
    have hL0 : L (F x) ≠ 0 := by
      change @inner ℂ E _ (F x) (F x) ≠ 0
      exact inner_self_ne_zero.mpr (h0 x hx)
    have hcont : ContinuousAt (fun y => L (F y)) x :=
      L.continuous.continuousAt.comp ((hF.differentiableAt (hU.mem_nhds hx)).continuousAt)
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ L (F y) ≠ 0 := by
      filter_upwards [hU.mem_nhds hx, hcont.eventually_ne hL0] with y hy hy0
      exact ⟨hy, hy0⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    have hsub : ball x r ⊆ U := fun y hy => (hball y hy).1
    let N : V → E := fun y => (L (F y))⁻¹ • F y
    have hN : DifferentiableOn ℂ N (ball x r) :=
      ((L.differentiable.comp_differentiableOn (hF.mono hsub)).inv
        (fun y hy => (hball y hy).2)).smul (hF.mono hsub)
    have hnorm : ∀ y ∈ ball x r, L (N y) = 1 := by
      intro y hy
      simp [N, map_smul, smul_eq_mul, (hball y hy).2]
    refine ⟨ball x r, isOpen_ball, by simpa using hr, N, hN, L, hnorm, ?_⟩
    intro y hy
    calc
      Projectivization.mk ℂ (N y) (ne_zero_of_linear_eq_one (hnorm y hy)) =
          Projectivization.mk ℂ (F y) (h0 y (hsub hy)) := by
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        exact ⟨(L (F y))⁻¹, rfl⟩
      _ = f y := hrep y (hsub hy)
  · rintro ⟨U, hU, hx, F, hF, L, hL, hrep⟩
    exact ⟨U, hU, hx, F, hF, fun y hy => ne_zero_of_linear_eq_one (hL y hy), hrep⟩

/-- Flatness of the actual directional metric in one local holomorphic lift.
The theorem below proves that the choice of lift does not affect this property. -/
def HasFlatMetricAt (f : V → Projectivization ℂ E) (x : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → E, DifferentiableOn ℂ F U ∧
      ∃ h0 : ∀ y ∈ U, F y ≠ 0,
        (∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) ∧
          ∀ u : V, directionalMetric F x u = ‖u‖ ^ 2

/-- The flatness property includes an actual local holomorphic lift. -/
theorem HasFlatMetricAt.hasHolomorphicLiftAt {f : V → Projectivization ℂ E} {x : V}
    (h : HasFlatMetricAt f x) : HasHolomorphicLiftAt f x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep, _⟩ := h
  exact ⟨U, hU, hx, F, hF, h0, hrep⟩

variable [CompleteSpace E]

/-- Intrinsic flatness can be checked in any supplied local holomorphic lift.
Two initially different domains are intersected before applying the proved
projective invariance of the actual directional metric. -/
theorem hasFlatMetricAt_iff_of_lift {f : V → Projectivization ℂ E} {x : V}
    {U : Set V} {F : V → E}
    (hU : IsOpen U) (hx : x ∈ U) (hF : DifferentiableOn ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) :
    HasFlatMetricAt f x ↔ ∀ u : V, directionalMetric F x u = ‖u‖ ^ 2 := by
  constructor
  · rintro ⟨W, hW, hxW, G, hG, hG0, hGrep, hGflat⟩ u
    have hproj : ∀ y (hy : y ∈ U ∩ W),
        Projectivization.mk ℂ (F y) (h0 y hy.1) =
          Projectivization.mk ℂ (G y) (hG0 y hy.2) := by
      intro y hy
      exact (hrep y hy.1).trans (hGrep y hy.2).symm
    exact (directionalMetric_eq_of_projectivization_eq (hU.inter hW)
      (hF.mono inter_subset_left) (hG.mono inter_subset_right)
      (fun y hy => h0 y hy.1) (fun y hy => hG0 y hy.2) hproj ⟨hx, hxW⟩ u).trans
      (hGflat u)
  · intro hflat
    exact ⟨U, hU, hx, F, hF, h0, hrep, hflat⟩

end
end SedenionicHopf.ProjectiveHolomorphic
