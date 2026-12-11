import SedenionicHopf.BargmannInput

/-!
# Uniform large-ball estimates from local patch bounds

Cover the fixed closed ball by finitely many patches. Translation and
dilation then give the same number of patches for every center and scale.
-/

namespace SedenionicHopf.PatchCover

open MeasureTheory Metric EuclideanWirtinger

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- A uniform bound on small balls controls the integral over any ball
whose radius is a fixed multiple of the same scale. -/
theorem cover (n : ℕ) (C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {R A : ℝ}, 0 < R → 0 ≤ A →
      ∀ (g : Source n → ℝ), Continuous g → (∀ x, 0 ≤ g x) →
      (∀ z, (∫ x in ball z (δ * R), g x) ≤ A) →
      ∀ z, (∫ x in ball z (C₀ * R), g x) ≤ N * A := by
  classical
  obtain ⟨s, _, hs⟩ := (isCompact_closedBall (0 : Source n) C₀).elim_nhds_subcover
    (fun w => ball w δ) (fun _ _ => ball_mem_nhds _ hδ)
  refine ⟨s.card, by positivity, ?_⟩
  intro R A hR _ g hc hn ha z
  let E (w : Source n) := ball (z + R • w) (δ * R)
  have hcov (x) (hx : x ∈ ball z (C₀ * R)) : ∃ w ∈ s, x ∈ E w := by
    have hy : R⁻¹ • (x - z) ∈ closedBall (0 : Source n) C₀ := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
        inv_mul_le_iff₀ hR, mul_comm, ← dist_eq_norm]
      exact (mem_ball.mp hx).le
    obtain ⟨w, hw, hw'⟩ := Set.mem_iUnion₂.mp (hs hy)
    refine ⟨w, hw, mem_ball.mpr ?_⟩
    calc
      dist x (z + R • w) = ‖R • (R⁻¹ • (x - z) - w)‖ := by
        rw [dist_eq_norm, smul_sub, smul_inv_smul₀ hR.ne', sub_add_eq_sub_sub]
      _ = R * dist (R⁻¹ • (x - z)) w := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, dist_eq_norm]
      _ < δ * R := (mul_lt_mul_of_pos_left (mem_ball.mp hw') hR).trans_eq (mul_comm _ _)
  have hi (c : Source n) (r : ℝ) : Integrable ((ball c r).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall)
  have hiE (w) : Integrable ((E w).indicator g) := hi _ _
  have hp (x w) : 0 ≤ (E w).indicator g x := Set.indicator_nonneg (fun y _ => hn y) x
  have hpoint : (ball z (C₀ * R)).indicator g ≤ fun x => ∑ w ∈ s, (E w).indicator g x := by
    intro x
    by_cases hx : x ∈ ball z (C₀ * R)
    · obtain ⟨w, hw, hw'⟩ := hcov x hx
      rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hw' g]
      exact Finset.single_le_sum (fun i _ => hp x i) hw
    · rw [Set.indicator_of_not_mem hx]
      exact Finset.sum_nonneg fun w _ => hp x w
  rw [← integral_indicator measurableSet_ball]
  refine (integral_mono (hi _ _) (integrable_finset_sum s fun w _ => hiE w) hpoint).trans ?_
  rw [integral_finset_sum s fun w _ => hiE w]
  calc
    _ ≤ ∑ _w ∈ s, A := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [integral_indicator (show MeasurableSet (E w) from measurableSet_ball)]
      exact ha _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The volume factor for the same dilation, including dimension zero. -/
theorem volume_ball (n : ℕ) (C₀ : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {R : ℝ}, 0 < R → ∀ z : Source n,
      volume.real (ball z (C₀ * R)) ≤ V * R ^ (2 * n) := by
  refine ⟨volume.real (ball (0 : Source n) C₀), measureReal_nonneg, ?_⟩
  intro R hR z
  rw [mul_comm C₀, measureReal_def, Measure.addHaar_ball_mul_of_pos volume z hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), BargmannInput.dim,
    mul_comm, measureReal_def]

end

end SedenionicHopf.PatchCover
