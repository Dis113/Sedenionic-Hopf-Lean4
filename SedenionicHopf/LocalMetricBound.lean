import SedenionicHopf.LocalEnergyMonotone
import SedenionicHopf.MetricDoubling

/-!
# Uniform local metric bounds from an integrated trace error

No sign condition on the deficit is required. The integral threshold and
the bound on the metric depend only on the source dimension. The proof
first selects one outer radius. Monotonicity and doubling then control
the metric on every unit ball centered in the intermediate polydisk.
-/

namespace SedenionicHopf.LocalMetricBound

open Set Metric MeasureTheory EuclideanWirtinger ProjectiveMetric
  ProjectiveHolomorphic ProjectedCovector Chapter20MeanGeometry
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

theorem margin {n : ℕ} [NeZero n] {Q : ℝ} (hQ : 2 ≤ Q)
    {x : Source n} (hx : x ∈ euclideanClosedPolydisk n (2 * Q ^ 2)) :
    20 * Real.sqrt (n : ℝ) + 2 + ‖x‖ < 20 * Real.sqrt (n : ℝ) * Q ^ 2 := by
  have hn : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hx' := norm_le_sqrt_mul_of_mem_closedPolydisk (by positivity) hx
  have h4 : 4 ≤ Q ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (n : ℝ))]

/-- A local derivative estimate independent of both Q and the target
dimension. The datum is the absolute trace error on the outer ball. -/
theorem uniform (n : ℕ) [NeZero n] :
    ∃ δ L : ℝ, 0 < δ ∧ 1 ≤ L ∧
    ∀ {d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {Q : ℝ},
      2 ≤ Q → let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun z => |projectiveDeficit f z|) U →
      (∫ z in U, |projectiveDeficit f z|) ≤ δ →
      ∀ x ∈ euclideanClosedPolydisk n (2 * Q ^ 2), ∀ y ∈ ball x 1,
        ∀ u : Source n, projectiveDirectionalMetric f y u ≤ L ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨ε,hε,hbound⟩ := MetricDoubling.exists_bound n
  obtain ⟨R,δ,hR,h1,hδ,hsmall⟩ := LocalEnergyMonotone.small_mass n hε
  obtain ⟨L,hL,h⟩ := hbound R hR h1
  refine ⟨δ,L,hδ,hL,?_⟩
  intro d f Q hQ U hf hi he x hx y hy
  have hm := margin hQ hx
  have hy' : ‖y‖ ≤ 1 + ‖x‖ := by
    rw [mem_ball_iff_norm] at hy
    linarith [norm_sub_norm_le y x]
  have hn : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hyu : ball y 3 ⊆ U := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hg : ContinuousOn (fun z => |projectiveDeficit f z|) U :=
    fun z hz => (analyticAt_projectiveDeficit (hf z hz)).continuousAt.abs.continuousWithinAt
  apply h (fun z hz => hf z (hyu hz))
  intro c hc
  have hc' : ‖c‖ ≤ 1 + ‖y‖ := by
    rw [mem_closedBall, dist_eq_norm] at hc
    linarith [norm_sub_norm_le c y]
  exact hsmall measurableSet_ball hf hg hi (fun _ _ => le_rfl) he c
    (ball_subset_ball' (by rw [dist_zero_right]; linarith))

end
end SedenionicHopf.LocalMetricBound
