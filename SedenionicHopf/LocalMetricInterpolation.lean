import SedenionicHopf.LocalMetricBound
import SedenionicHopf.Chapter20ExactDeficit

/-!
# From a signed directional mean to a pointwise bound

The same majorant works in every unit direction. The interpolation
order grows linearly in Q, so the exponential rate is preserved.
-/

namespace SedenionicHopf.LocalMetricInterpolation

open Set Metric MeasureTheory EuclideanWirtinger ProjectiveMetric ProjectiveHolomorphic
  ProjectedCovector UniformProjectiveChart AnalyticMetricDeficit Chapter20ExactDeficit
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The volume ratio costs Q^(4n) and evaluating the approximating
polynomial costs Q^(2n). No sign restriction is made on the metric. -/
theorem uniform (n : ℕ) [NeZero n] {B L : ℝ} (hB : 0 < B) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q η : ℝ}, 2 ≤ Q → Real.exp (-B * Q) ≤ η →
      ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)) (g : Source n → ℝ),
      let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → ContinuousOn g U → IntegrableOn g U →
      (∀ z ∈ U, ∀ v : Source n, ‖v‖ ≤ 1 → |projectiveDirectionalMetric f z v - ‖v‖ ^ 2| ≤ g z) →
      (∫ z in U, g z) / volume.real U ≤ η →
      ∀ x ∈ euclideanClosedPolydisk n (2 * Q ^ 2),
      (∀ y ∈ ball x 1, ∀ u : Source n, projectiveDirectionalMetric f y u ≤ L ^ 2 * ‖u‖ ^ 2) →
      ∀ v : Source n, ‖v‖ ≤ 1 →
        |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ C * Q ^ (6 * n) * η := by
  let H := 20 * Real.sqrt (n : ℝ)
  let ρ := chartRadius / L
  let r := ρ / 8
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hH : 0 < H := by unfold H; positivity
  have hL' := zero_lt_one.trans_le hL
  have hρ := div_pos chartRadius_pos hL'
  have hr : 0 < r := div_pos hρ (by norm_num)
  have hρ1 : ρ ≤ 1 := (div_le_one hL').mpr (LocalMetricPeak.radius_le_one.trans hL)
  have hr1 : r ≤ 1 := by unfold r; linarith
  have hA : 0 ≤ 2 * chartExtensionBound ρ := mul_nonneg (by norm_num) (chartExtensionBound_nonneg _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(B / Real.log 2 + 2) ^ (2 * n) * 2 ^ (2 * n) *
    (H ^ (2 * n) * (r ^ (2 * n))⁻¹ + 2 * chartExtensionBound ρ), by positivity, ?_⟩
  intro Q η hQ hη d f g U hf hg hi hdom hmean x hx hm v hv
  have hQ1 : 1 ≤ Q := by linarith
  have hmargin := LocalMetricBound.margin hQ hx
  have hm1 : 1 + ‖x‖ < H * Q ^ 2 := by
    unfold H
    linarith [Real.sqrt_nonneg (n : ℝ)]
  have hsub : ball x 1 ⊆ U := ball_subset_ball' (by rw [dist_zero_right]; exact hm1.le)
  have hmr : r + ‖x‖ < H * Q ^ 2 := by linarith
  have hsub' : closedBall x r ⊆ U := closedBall_subset_ball' (by rw [dist_zero_right]; exact hmr)
  obtain ⟨k,hk,horder,htail⟩ := choose_order hρ hB le_rfl hQ1
  obtain ⟨p,hp,herr⟩ := LocalMetricTaylor.exists_series (x := x) (f := f) hL'
    (fun y hy => hf y (hsub (ball_subset_ball hρ1 hy)))
    (fun y hy => hm y (ball_subset_ball hρ1 hy)) v hv k
  have hη0 := (Real.exp_pos _).le.trans hη
  let A := 2 * chartExtensionBound ρ * (ρ / 4)⁻¹ ^ k
  have hpos : 0 ≤ A := mul_nonneg hA (pow_nonneg (inv_nonneg.mpr (div_nonneg hρ.le (by norm_num))) _)
  have hpoint := ExactMeanBall.signed_mean_remainder_bound (volume : Measure (Source n))
    hk (fun y => projectiveDirectionalMetric f y v - ‖v‖ ^ 2) g p x hp r (H * Q ^ 2)
    A η hr hη0 (hg.mono hsub') hi (fun y hy => hdom y hy v hv) hmr hmean
    (fun h hh => (herr h hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hh k) hpos))
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [hdim] at hpoint
  rw [show 6 * n = 3 * (2 * n) by omega]
  exact hpoint.trans (interpolation_cost (2 * n) hQ1 hH hr hA hη0 horder
    (htail.trans (mul_le_mul_of_nonneg_left hη hA)))

end
end SedenionicHopf.LocalMetricInterpolation
