import SedenionicHopf.BargmannLift
import SedenionicHopf.Chapter20MeanDeficit

/-!
# Gaussian reproduction on a closed ball

An average over complex rotations of the ball reduces the reproducing
identity to the one-variable Cauchy formula. The closed ball is taken
strictly inside the original domain. All estimates and integrals use
the Euclidean norm on the vector target.
-/

namespace SedenionicHopf.BargmannLocalMean

open MeasureTheory Metric Set Filter Complex EuclideanWirtinger
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

private theorem zero_circle {g : ℂ → Source d} (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (h0 : g 0 = 0) :
    (∫ t : ℝ in Ioc 0 (2 * π), g (circleMap 0 1 t)) = 0 := by
  have h := hg.circleIntegral_sub_inv_smul (mem_ball_self (x := (0 : ℂ)) zero_lt_one)
  rw [h0, smul_zero] at h
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [← smul_right_inj I_ne_zero, smul_zero]
  rw [← intervalIntegral.integral_smul, ← h]
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have hn : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_circleMap_zero])
  dsimp only
  rw [deriv_circleMap, sub_zero, smul_smul, mul_comm _ I, mul_inv_cancel_right₀ hn]

private def rotation (n : ℕ) (t : ℝ) : Source n ≃ₗᵢ[ℝ] Source n where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ (Source n) (circleMap 0 1 t)
    (norm_ne_zero_iff.mp (by simp [norm_circleMap_zero]))).restrictScalars ℝ
  norm_map' x := by
    change ‖circleMap 0 1 t • x‖ = ‖x‖
    simp [norm_smul, norm_circleMap_zero]

private theorem rotate_integral (g : Source n → Source d) (s R : ℝ) :
    (∫ y in closedBall (0 : Source n) R, g (circleMap 0 1 s • y)) =
      ∫ y in closedBall (0 : Source n) R, g y := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← (rotation n s).measurePreserving.integral_comp
      (rotation n s).toHomeomorph.measurableEmbedding ((closedBall (0 : Source n) R).indicator g)]
  apply integral_congr_ae
  filter_upwards with y
  have he : rotation n s y ∈ closedBall (0 : Source n) R ↔
      y ∈ closedBall (0 : Source n) R := by simp [mem_closedBall]
  by_cases hy : y ∈ closedBall (0 : Source n) R
  · rw [indicator_of_mem hy, indicator_of_mem (he.mpr hy)]
    rfl
  · rw [indicator_of_not_mem hy, indicator_of_not_mem (mt he.mp hy)]

/-- A holomorphic vector vanishing at zero has vanishing radial mean
against the Gaussian on every closed ball in its domain. -/
theorem zero_mean {f : Source n → Source d} {R : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (h0 : f 0 = 0) :
    (∫ y in closedBall (0 : Source n) R, Real.exp (-π * ‖y‖ ^ 2) • f y) = 0 := by
  let S := closedBall (0 : Source n) R
  let g (y : Source n) := Real.exp (-π * ‖y‖ ^ 2) • f y
  let H (t : ℝ) (y : Source n) := g (circleMap 0 1 t • y)
  have hrot (s : ℝ) : (∫ y in S, H s y) = ∫ y in S, g y := rotate_integral g s R
  have hg : ContinuousOn g S :=
    (show Continuous (fun x : Source n => Real.exp (-π * ‖x‖ ^ 2)) by
      fun_prop).continuousOn.smul hf.continuousOn
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 (2 * π) ×ˢ S) := by
    apply hg.comp (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd).continuousOn
    intro p hp
    simpa [Function.comp_apply, S, mem_closedBall, norm_smul, norm_circleMap_zero] using
      (show p.2 ∈ S from hp.2)
  have hh : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Subset.refl _))
  have hmean (x : Source n) (hx : x ∈ S) : (∫ t : ℝ in Ioc 0 (2 * π), H t x) = 0 := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => f (z • x)) (closedBall 0 1) := by
      apply hf.comp (differentiable_id.smul_const x).differentiableOn
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz ⊢
      rw [mem_closedBall, dist_zero_right] at hx
      change ‖z • x‖ ≤ R
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hx
    have he (t : ℝ) : H t x = Real.exp (-π * ‖x‖ ^ 2) • f (circleMap 0 1 t • x) := by
      simp only [H, g, norm_smul, norm_circleMap_zero, abs_one, one_mul]
    simp_rw [he, integral_smul, zero_circle hd (by simpa using h0), smul_zero]
  have hs := integral_integral_swap (f := H) hh
  simp_rw [hrot] at hs
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
      setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 0) hmean, integral_zero] at hs
  exact (smul_eq_zero.mp hs).resolve_left (by positivity)

end
end SedenionicHopf.BargmannLocalMean
