import SedenionicHopf.GlobalProjectiveLiftTransport
import SedenionicHopf.GlobalProjectiveLiftSpace
import SedenionicHopf.ProjectedCovector

/-!
# Constructing the initial analytic homogeneous lift in Lemma 20.3

The hypotheses are the actual local holomorphic representative and the
actual contractive projective metric bound. A finite product of intrinsic
orthogonal projectors constructs a smooth nonzero frame on a sufficiently
large closed ball. Its explicit closed Dolbeault form is solved by finitely
many actual Cauchy--Green integrals, and exponential rescaling produces the
required analytic nonzero representative near a prescribed closed polydisk.
-/

namespace SedenionicHopf.GlobalProjectiveLift

open Complex Set Metric
open scoped ContDiff Topology
open CauchyPolydisk UniformProjectiveChart ProjectiveHolomorphic
  GlobalProjectiveLiftTransport GlobalProjectiveLiftSpace

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- An actually holomorphic contractive projective map admits a constructed
analytic nonzero homogeneous lift on a neighborhood of each prescribed
closed coordinate polydisk. No global lift or Dolbeault solution is assumed. -/
theorem exists_analytic_lift_on_closed_coordinatePolydisk {n : ℕ}
    (e : V ≃L[ℂ] Space n) {f : V → Projectivization ℂ E}
    (hcontract : ∀ x, HasContractiveMetricAt f x) (s : ℝ) :
    ∃ U : Set V, IsOpen U ∧ e ⁻¹' closedPolydisk n s ⊆ U ∧
      ∃ F : V → E, AnalyticOnNhd ℂ F U ∧
        ∃ h0 : ∀ x ∈ U, F x ≠ 0,
          ∀ x (hx : x ∈ U), Projectivization.mk ℂ (F x) (h0 x hx) = f x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let r : ℝ := |s| + 1
  let R : ℝ := |s| + 2
  have hrR : r < R := by dsimp [r, R]; linarith
  have hs : s < r := by dsimp [r]; linarith [le_abs_self s]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨S, hS, hS0, hSrep⟩ :=
    exists_smooth_lift_on_closedPolydisk_coordinates e.symm hcontract hR
  let f' : Space n → Projectivization ℂ E := fun z => f (e.symm z)
  have h0 : ∀ z ∈ polydisk n R, S z ≠ 0 :=
    fun z hz => hS0 z (polydisk_subset_closedPolydisk n R hz)
  have hrep : ∀ z (hz : z ∈ polydisk n R),
      Projectivization.mk ℂ (S z) (h0 z hz) = f' z :=
    fun z hz => hSrep z (polydisk_subset_closedPolydisk n R hz)
  have hhol : ∀ z ∈ polydisk n R, HasHolomorphicLiftAt f' z := by
    intro z _
    exact hasHolomorphicLiftAt_comp_equiv e.symm
      (hcontract (e.symm z)).hasHolomorphicLiftAt
  obtain ⟨G, hG, hG0, hGrep⟩ := exists_analytic_lift_on_smaller_polydisk
    hrR hS.contDiffOn h0 hrep hhol
  let U : Set V := e ⁻¹' polydisk n r
  have hU : IsOpen U := (CauchyPolydiskAnalytic.isOpen_polydisk n r).preimage e.continuous
  let F : V → E := fun x => G (e x)
  have hFD : DifferentiableOn ℂ F U :=
    hG.differentiableOn.comp e.differentiable.differentiableOn (fun _ hx => hx)
  have hF0 : ∀ x ∈ U, F x ≠ 0 := fun x hx => hG0 (e x) hx
  refine ⟨U, hU, ?_, F,
    FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hFD, hF0, ?_⟩
  · intro x hx j
    exact (hx j).trans_lt hs
  · intro x hx
    simpa only [f', ContinuousLinearEquiv.symm_apply_apply] using hGrep (e x) hx

/-- The initial lift in the standard Euclidean source, on an actual open
neighborhood of the closed polydisk required by the quantitative gauge. -/
theorem exists_analytic_lift_on_euclideanClosedPolydisk (n : ℕ)
    {f : EuclideanWirtinger.Source n → Projectivization ℂ E}
    (hcontract : ∀ x, HasContractiveMetricAt f x) (R : ℝ) :
    ∃ U : Set (EuclideanWirtinger.Source n), IsOpen U ∧
      ProjectedCovector.euclideanClosedPolydisk n R ⊆ U ∧
      ∃ F : EuclideanWirtinger.Source n → E, AnalyticOnNhd ℂ F U ∧
        ∃ h0 : ∀ x ∈ U, F x ≠ 0,
          ∀ x (hx : x ∈ U), Projectivization.mk ℂ (F x) (h0 x hx) = f x := by
  simpa only [ProjectedCovector.euclideanClosedPolydisk, closedPolydisk, Set.preimage_setOf_eq] using
    exists_analytic_lift_on_closed_coordinatePolydisk
      (EuclideanSpace.equiv (Fin n) ℂ) hcontract R

end
end SedenionicHopf.GlobalProjectiveLift
