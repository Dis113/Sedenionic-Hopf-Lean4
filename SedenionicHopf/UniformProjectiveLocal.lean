import SedenionicHopf.UniformProjectiveDifferential

namespace SedenionicHopf.UniformProjectiveChart

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Contractivity at a point in an actual local nonzero holomorphic lift.
This contains only the original local holomorphic and metric hypotheses. -/
def HasContractiveMetricAt (f : V → Projectivization ℂ E) (x : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → E, DifferentiableOn ℂ F U ∧
      ∃ h0 : ∀ y ∈ U, F y ≠ 0,
        (∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y) ∧
          ∀ u : V, DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2

/-- A contractive local metric includes the actual local holomorphic lift. -/
theorem HasContractiveMetricAt.hasHolomorphicLiftAt
    {f : V → Projectivization ℂ E} {x : V} (h : HasContractiveMetricAt f x) :
    ProjectiveHolomorphic.HasHolomorphicLiftAt f x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep, _⟩ := h
  exact ⟨U, hU, hx, F, hF, h0, hrep⟩

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The intrinsic projected section is real differentiable, directly from a
local holomorphic representative of the projective map. -/
theorem differentiableAt_lineProjection_apply
    {f : V → Projectivization ℂ E} {x : V}
    (h : ProjectiveHolomorphic.HasHolomorphicLiftAt f x) (e : E) :
    DifferentiableAt ℝ (fun y => lineProjection (f y) e) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := h
  have heq : (fun y => lineProjection (f y) e) =ᶠ[𝓝 x]
      (fun y => vectorProjection (F y) e) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← hrep y hy, lineProjection_mk]
  exact (differentiableAt_vectorProjection_apply
    ((hF.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ) (h0 x hx) e).congr_of_eventuallyEq heq

/-- Actual contractivity controls the real derivative of the intrinsic
projection section, independently of target dimension. -/
theorem norm_fderiv_lineProjection_apply_le
    {f : V → Projectivization ℂ E} {x : V}
    (h : HasContractiveMetricAt f x) (e : E) :
    ‖fderiv ℝ (fun y => lineProjection (f y) e) x‖ ≤
      (2 * Real.sqrt Real.pi) * ‖e‖ := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep, hmetric⟩ := h
  have heq : (fun y => lineProjection (f y) e) =ᶠ[𝓝 x]
      (fun y => vectorProjection (F y) e) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← hrep y hy, lineProjection_mk]
  rw [heq.fderiv_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  calc
    ‖fderiv ℝ (fun y => vectorProjection (F y) e) x u‖ ≤
        (2 * Real.sqrt Real.pi) * ‖u‖ * ‖e‖ :=
      norm_fderiv_vectorProjection_apply_le (hF.differentiableAt (hU.mem_nhds hx))
        (h0 x hx) (hmetric u) e
    _ = ((2 * Real.sqrt Real.pi) * ‖e‖) * ‖u‖ := by ring

/-- A globally contractive projective map has a dimension-uniform Lipschitz
bound for each actual projected section. -/
theorem norm_lineProjection_apply_sub_le
    {f : V → Projectivization ℂ E} (h : ∀ x, HasContractiveMetricAt f x)
    (x y : V) (e : E) :
    ‖lineProjection (f y) e - lineProjection (f x) e‖ ≤
      ((2 * Real.sqrt Real.pi) * ‖e‖) * ‖y - x‖ := by
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => differentiableAt_lineProjection_apply (h z).hasHolomorphicLiftAt e)
    (fun z _ => norm_fderiv_lineProjection_apply_le (h z) e)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)

/-- The entire operator-valued projector map has a dimension-uniform
Lipschitz bound in the actual operator norm. -/
theorem norm_lineProjection_sub_le
    {f : V → Projectivization ℂ E} (h : ∀ x, HasContractiveMetricAt f x)
    (x y : V) :
    ‖lineProjection (f y) - lineProjection (f x)‖ ≤
      (2 * Real.sqrt Real.pi) * ‖y - x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro e
  calc
    ‖(lineProjection (f y) - lineProjection (f x)) e‖ ≤
        ((2 * Real.sqrt Real.pi) * ‖e‖) * ‖y - x‖ :=
      norm_lineProjection_apply_sub_le h x y e
    _ = ((2 * Real.sqrt Real.pi) * ‖y - x‖) * ‖e‖ := by ring

end
end SedenionicHopf.UniformProjectiveChart
