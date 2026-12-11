import SedenionicHopf.Chapter20WindowLift
import SedenionicHopf.BargmannInput
import SedenionicHopf.ProjectiveCapacity

/-!
# The first-moment center for Theorem 20.13

At exponent one, contractivity identifies the absolute deficit with the
deficit on the entire input ball. The window and the controlled lift are
centered at the same point. The normalization uses the exact Gaussian
mass and the boundary loss is at most a factor of two.
-/

namespace SedenionicHopf.MeanCenter

open MeasureTheory Metric Filter EuclideanWirtinger UniformProjectiveChart
  ProjectiveMetric ProjectiveTranslation GaussianWindowNorms GaussianWindowCenter
  Chapter20MeanDeficit Chapter20WindowLift BargmannInput

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {Q L : ℝ}

/-- The contractive deficit is integrable even for a map defined only
on the open input ball, with no boundary regularity. -/
theorem integrable (hf : ∀ z ∈ ball (0 : Source n) L, HasContractiveMetricAt f z) :
    IntegrableOn (projectiveDeficit f) (ball 0 L) := by
  have hc : ContinuousOn (projectiveDeficit f) (ball 0 L) :=
    fun z hz => (analyticAt_projectiveDeficit (hf z hz).hasHolomorphicLiftAt).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun _ : Source n => (1 : ℝ)) (ball 0 L) :=
    integrableOn_const.mpr (.inr measure_ball_lt_top)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_of_nonneg (projectiveDeficit_nonneg (hf z hz))]
  exact sub_nonneg.mp (ProjectiveCapacity.energy_nonneg f z)

/-- Comparison with the polynomial envelope used in the local lift. -/
theorem scale_le (n : ℕ) (hQ : 1 ≤ Q) : Q ^ (3 / 2 - (n : ℝ)) ≤ Q ^ 2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem mean_eq (hf : ∀ z ∈ ball (0 : Source n) L, HasContractiveMetricAt f z) :
    pMean (fun z => |projectiveDeficit f z|) 1 L = meanDeficit f L := by
  simp only [pMean, meanDeficit, Real.rpow_one, inv_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  exact abs_of_nonneg (projectiveDeficit_nonneg (hf z hz))

/-- The first-moment centering step with constants independent of target
dimension, positive window width and contractive map. -/
theorem centered (n : ℕ) [NeZero n] {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)) {S : ℝ},
      let T := Q ^ 2
      0 < S → (∀ z ∈ ball (0 : Source n) (Q ^ 3), HasContractiveMetricAt f z) →
      meanDeficit f (Q ^ 3) ≤ Q ^ 2 * Real.exp (-B * Q) →
      ∃ c : Source n, let g := fun y => f (c + y)
        ∃ G : Source n → Source d,
        ∃ hg : Good T (C * Q ^ (2 + 2 * n + 6 * n + 4) * Real.exp (-B * Q)) G,
          (∀ y (hy : y ∈ ball (0 : Source n) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = g y) ∧
          (∀ y ∈ ball (0 : Source n) T, HasContractiveMetricAt g y) ∧
          IntegrableOn (fun y => W S y * projectiveDeficit g y) (ball 0 T) ∧
          (∫ y in ball (0 : Source n) T, W S y * projectiveDeficit g y) ≤
            2 * (S ^ 2) ^ n * meanDeficit f (Q ^ 3) := by
  obtain ⟨C,hC,h⟩ := Chapter20WindowLift.uniform n 1 hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h 2, eventually_ge_atTop (80 * n * Real.sqrt (n : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with Q hcenter hQ hp
  intro d f S T hS hf hmean
  have hi := integrable hf
  have habs : IntegrableOn (fun z => |projectiveDeficit f z| ^ (1 : ℝ)) (ball 0 (Q ^ 3)) := by
    refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    rw [Real.rpow_one, abs_of_nonneg (projectiveDeficit_nonneg (hf z hz))]
  obtain ⟨c,hc,⟨G,hG,hn,hrep,hv⟩,_⟩ :=
    hcenter f (h := fun z => |projectiveDeficit f z|) (p := 1) hS le_rfl
      (fun z hz => (hf z hz).hasHolomorphicLiftAt) (.inr ⟨rfl,.inl hf⟩)
      habs
      (by rw [mean_eq hf, one_mul]; exact hmean)
  have hmem (y : Source n) (hy : y ∈ ball 0 T) : c + y ∈ ball 0 (Q ^ 3) := by
    apply hc.interior
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    exact (mem_ball_zero_iff.mp hy).le.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  let g := fun y => f (c + y)
  have he : Set.EqOn (fun y => W S y ^ (1 : ℝ) * |projectiveDeficit f (c + y)| ^ (1 : ℝ))
      (fun y => W S y * projectiveDeficit g y) (ball 0 T) := by
    intro y hy
    simp only [g, translate_deficit, Real.rpow_one,
      abs_of_nonneg (projectiveDeficit_nonneg (hf _ (hmem y hy)))]
  refine ⟨c,G,⟨hG,hn,hv⟩,hrep,fun y hy => translate_contractive c y (hf _ (hmem y hy)),
    hc.weighted_integrable.congr_fun he measurableSet_ball,?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball he]
  refine hc.weighted.trans ?_
  rw [mean_eq hf, Real.rpow_one, div_one, ← mul_pow, show 2 * (S ^ 2 / 2) = S ^ 2 by ring]
  have hnn : 0 ≤ meanDeficit f (Q ^ 3) := div_nonneg
    (setIntegral_nonneg measurableSet_ball fun z hz => projectiveDeficit_nonneg (hf z hz))
    measureReal_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [(div_le_one hp).mpr hQ] : 1 + 80 * n * Real.sqrt (n : ℝ) / Q ≤ 2)
    (by positivity)) hnn

end
end SedenionicHopf.MeanCenter
