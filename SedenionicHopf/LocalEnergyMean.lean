import SedenionicHopf.LocalProjectiveLift
import SedenionicHopf.RadialMean
import SedenionicHopf.ProjectiveTranslation

/-!
# Local energy of a projective map

The mass at scale t is t² times a weighted average, with a common
unnormalized weight on the unit ball. Small total absolute deficit
bounds the mass at a fixed radius, uniformly in the center.
-/

namespace SedenionicHopf.LocalEnergyMean

open Set Metric Filter MeasureTheory EuclideanWirtinger ProjectiveMetric
  ProjectiveHolomorphic ProjectiveTranslation PeriodicPotential
open scoped Pointwise Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)}
  {c : Source n} {R : ℝ}

def mass (f : Source n → Projectivization ℂ (Source d)) (c : Source n) (t : ℝ) : ℝ :=
  t ^ 2 * (∫ y in closedBall (0 : Source n) 1,
    (1 - ‖y‖ ^ 2) ^ 2 * (1 - projectiveDeficit f (c + t • y)))

theorem mass_bound {U : Set (Source n)} (hf : ∀ z ∈ U, HasHolomorphicLiftAt f z)
    (hR : 0 < R) (hc : closedBall c R ⊆ U) {g : Source n → ℝ}
    (hg : ContinuousOn g U) (hi : IntegrableOn g U)
    (he : ∀ x ∈ U, |projectiveDeficit f x| ≤ g x)
    (hu : MeasurableSet U) (hsmall : (∫ z in U, g z) ≤ R ^ Module.finrank ℝ (Source n)) :
    mass f c R ≤ R ^ 2 * (volume.real (closedBall (0 : Source n) 1) + 1) := by
  let K := closedBall (0 : Source n) 1
  let P : Source n → Source n := fun y => c + R • y
  have hP : MapsTo P K U := by
    intro y hy
    apply hc
    rw [mem_closedBall, dist_eq_norm, show P y - c = R • y by simp [P], norm_smul,
      Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (by simpa [K, mem_closedBall] using hy)
  have hpc : ContinuousOn P K := (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
  have hg' : IntegrableOn (g ∘ P) K := (hg.comp hpc hP).integrableOn_compact (isCompact_closedBall _ _)
  have hd : ContinuousOn (projectiveDeficit f) U := fun x hx =>
    (analyticAt_projectiveDeficit (hf x hx)).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun y : Source n =>
      (1 - ‖y‖ ^ 2) ^ 2 * (1 - projectiveDeficit f (P y))) K :=
    ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow 2).mul
      (continuousOn_const.sub (hd.comp hpc hP))
  have hi1 : IntegrableOn (fun _ : Source n => (1 : ℝ)) K :=
    integrableOn_const.2 (Or.inr measure_closedBall_lt_top)
  have hcomp : (∫ y in K, (1 - ‖y‖ ^ 2) ^ 2 * (1 - projectiveDeficit f (P y))) ≤
      ∫ y in K, 1 + (g ∘ P) y := by
    apply setIntegral_mono_on (hl.integrableOn_compact (isCompact_closedBall _ _))
      (hi1.add hg') measurableSet_closedBall
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa [K, mem_closedBall] using hy
    have hgy := he _ (hP hy)
    have hw : (1 - ‖y‖ ^ 2) ^ 2 ≤ 1 :=
      pow_le_one₀ (by nlinarith [norm_nonneg y]) (by nlinarith)
    exact (mul_le_mul_of_nonneg_left
      (show 1 - projectiveDeficit f (P y) ≤ 1 + g (P y) by linarith [(abs_le.mp hgy).1])
      (sq_nonneg _)).trans (mul_le_of_le_one_left (by linarith [abs_nonneg (projectiveDeficit f (P y))]) hw)
  have hloc := setIntegral_mono_set hi (s := closedBall c R) (by
    filter_upwards [ae_restrict_mem hu] with x hx
    exact (abs_nonneg _).trans (he x hx)) (Eventually.of_forall hc)
  have hchange : (∫ y in K, (g ∘ P) y) =
      (R ^ Module.finrank ℝ (Source n))⁻¹ * ∫ z in closedBall c R, g z := by
    change (∫ y in closedBall (0 : Source n) 1, g (c + R • y)) = _
    rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => g (c + y))
      (closedBall (0 : Source n) 1) hR, smul_unitClosedBall, Real.norm_of_nonneg hR.le,
      PolynomialMeanBall.integral_closedBall_add]
    rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply hcomp.trans
  rw [integral_add hi1 hg', setIntegral_const, smul_eq_mul, mul_one, hchange]
  exact add_le_add le_rfl (by
    rw [inv_mul_le_iff₀ (by positivity : 0 < R ^ Module.finrank ℝ (Source n)), mul_one]
    exact hloc.trans hsmall)

variable [NeZero n]

/-- A logarithmic potential on a translated neighborhood of the closed
unit ball. No representative at points outside the given domain is used. -/
theorem local_potential (hf : ∀ z ∈ ball c (20 * Real.sqrt (n : ℝ)), HasHolomorphicLiftAt f z) :
    ∃ v : Source n → ℝ, ContDiffOn ℝ 2 v (ball 0 1.5) ∧
      (∀ z ∈ ball (0 : Source n) 1.5, ∀ u, 0 ≤ lineTrace v u z) ∧
      ∀ z ∈ ball (0 : Source n) 1.5,
        (∑ j : Fin n, lineTrace v (EuclideanSpace.single j 1) z) =
          4 * π * n * (1 - projectiveDeficit f (c + z)) := by
  let g := fun y => f (c + y)
  have hg : ∀ x ∈ ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * 1), HasHolomorphicLiftAt g x := by
    intro x hx
    obtain ⟨U,hU,hx,F,hF,h0,hrep⟩ := hf (c+x) (by simpa [mem_ball, dist_eq_norm] using hx)
    have ht : Differentiable ℂ (fun y : Source n => c + y) := differentiable_id.const_add c
    exact ⟨(fun y => c + y) ⁻¹' U, hU.preimage ht.continuous, hx, fun y => F (c + y),
      hF.comp ht.differentiableOn (fun _ h => h), fun _ hy => h0 _ hy, fun _ hy => hrep _ hy⟩
  obtain ⟨U,hU,hpoly,F,hF,h0,hrep⟩ := LocalProjectiveLift.exists_lift zero_lt_one hg
  have hsub : ball (0 : Source n) 1.5 ⊆ U := fun x hx =>
    hpoly (ProjectedCovector.ball_subset_closedPolydisk n _ (ball_subset_ball (by norm_num) hx))
  let v := fun x => Real.log (‖F x‖ ^ 2)
  have hv := FubiniStudyHessian.contDiffOn_log_norm_sq hF h0
  have he (z) (hz : z ∈ ball (0 : Source n) 1.5) (u : Source n) :
      lineTrace v u z = 4 * π * DirectionalFubiniStudy.directionalMetric F z u := by
    have hm := DirectionalFubiniStudy.metricDensity_line_eq hU hF.differentiableOn (hsub hz)
      (h0 _ (hsub hz)) u
    unfold FubiniStudyMetric.metricDensity FubiniStudyPotential.potential at hm
    rw [div_eq_iff (by positivity : 4 * π ≠ 0)] at hm
    unfold lineTrace
    rw [← FubiniStudyHessian.laplacian_affine_line hU hv (hsub hz), hm, mul_comm]
  refine ⟨v, hv.mono hsub, fun z hz u => ?_, fun z hz => ?_⟩
  · rw [he z hz u]
    exact mul_nonneg (by positivity) (DirectionalFubiniStudy.directionalMetric_nonneg _ _ _)
  · rw [← translate_deficit, projectiveDeficit_eq_of_lift hU (hsub hz) hF.differentiableOn h0 hrep,
      sub_sub_cancel, HermitianTraceBound.energyDensity]
    simp_rw [he z hz, ← Finset.mul_sum]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
    ring

end
end SedenionicHopf.LocalEnergyMean
