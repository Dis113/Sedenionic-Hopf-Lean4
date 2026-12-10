import SedenionicHopf.GlobalProjectiveFrame
import SedenionicHopf.DolbeaultCoordinates

/-! # Transport of the constructed smooth frame to finite coordinates -/

namespace SedenionicHopf.GlobalProjectiveLiftTransport

open Complex Set Metric
open scoped ContDiff Topology
open CauchyPolydisk ProjectiveHolomorphic UniformProjectiveChart GlobalProjectiveFrame

noncomputable section

variable {V W E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Actual local holomorphic representatives pull back through a complex
continuous linear equivalence, without assuming any global lift. -/
theorem hasHolomorphicLiftAt_comp_equiv (e : W ≃L[ℂ] V)
    {f : V → Projectivization ℂ E} {x : W}
    (h : HasHolomorphicLiftAt f (e x)) :
    HasHolomorphicLiftAt (fun y => f (e y)) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := h
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, hx, fun y => F (e y), ?_,
    (fun y hy => h0 (e y) hy), ?_⟩
  · exact hF.comp e.differentiable.differentiableOn (fun _ hx => hx)
  · intro y hy
    exact hrep (e y) hy

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]

/-- The actual global smooth frame is transported to coordinates only
after its construction in the original metric norm. -/
theorem exists_smooth_lift_on_closedPolydisk_coordinates {n : ℕ}
    (e : Space n ≃L[ℂ] V) {f : V → Projectivization ℂ E}
    (hcontract : ∀ x, HasContractiveMetricAt f x) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Space n → E, ContDiff ℝ ∞ S ∧
      ∃ h0 : ∀ z ∈ closedPolydisk n R, S z ≠ 0,
        ∀ z (hz : z ∈ closedPolydisk n R),
          Projectivization.mk ℂ (S z) (h0 z hz) = f (e z) := by
  let B : ℝ := ‖e.toContinuousLinearMap‖ * R
  obtain ⟨U, hU, hball, S₀, hS₀, hS₀0, hS₀rep⟩ :=
    exists_smooth_lift_on_closedBall_of_contracting hcontract B
  have hmem {z : Space n} (hz : z ∈ closedPolydisk n R) : e z ∈ U := by
    apply hball
    rw [mem_closedBall, dist_zero_right]
    have hzN : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hz
    exact (e.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hzN (norm_nonneg _))
  let S : Space n → E := fun z => S₀ (e z)
  have hS : ContDiff ℝ ∞ S :=
    hS₀.comp (e.toContinuousLinearMap.restrictScalars ℝ).contDiff
  refine ⟨S, hS, (fun z hz => hS₀0 (e z) (hmem hz)), ?_⟩
  intro z hz
  exact hS₀rep (e z) (hmem hz)

end
end SedenionicHopf.GlobalProjectiveLiftTransport
