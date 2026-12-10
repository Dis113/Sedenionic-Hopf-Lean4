import SedenionicHopf.Chapter20ExactDeficit
import SedenionicHopf.Chapter20NearlyFlatLift

/-!
# Lemma 20.3 at the original exponential rate

The constant in the polynomial-loss estimate is chosen before the
target dimension, the exponent in the bounded interval and the map.
The same lift also satisfies the requested strict-rate bound once
the polynomial factor has been absorbed.
-/

namespace SedenionicHopf.Chapter20ExactLift

open Metric Set
open EuclideanWirtinger ProjectedCovector ExponentialAbsorption
  UniformProjectiveChart ProjectiveMetric Chapter20MeanGeometry Chapter20MeanDeficit
  Chapter20NearlyFlatLift Chapter20PointwiseGauge

noncomputable section

/-- **Lemma 20.3, exact rate.** For fixed n and B, one constant works
for all positive target dimensions and all exponents in (0,B]. -/
theorem lemma_20_3_exact (n : ℕ) [NeZero n] {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        HasGaussianLift f (dimensionScale n d ^ 2)
          (C * dimensionScale n d ^ (6 * n + 4) * Real.exp (-b * dimensionScale n d)) := by
  obtain ⟨C, hC, hmean⟩ := Chapter20ExactDeficit.exists_uniform_dimension_threshold n hB
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0 < gaugeConstant n := by
    have hp : 0 < (2 : ℝ) ^ n - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')
    unfold gaugeConstant
    positivity
  refine ⟨gaugeConstant n * C, mul_pos hg hC, ?_⟩
  intro d hd b hb hbB f hf hmeanf
  let Q := dimensionScale n d
  have hQ : 0 < Q := dimensionScale_pos n hd
  have hR : 0 < Q ^ 2 := pow_pos hQ 2
  obtain ⟨U, hU, hpoly, F, hF, hF0, hrep⟩ :=
    GlobalProjectiveLift.exists_analytic_lift_on_euclideanClosedPolydisk n hf (2 * Q ^ 2)
  have hcontract : ∀ x ∈ euclideanClosedPolydisk n (2 * Q ^ 2), ∀ u : Source n,
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2 := by
    intro x hx
    exact (hasContractiveMetricAt_iff_of_lift hU (hpoly hx) hF.differentiableOn hF0 hrep).mp (hf x)
  have hdeficit : ∀ x ∈ euclideanClosedPolydisk n (2 * Q ^ 2),
      1 - HermitianTraceBound.energyDensity F x ≤ C * Q ^ (6 * n) * Real.exp (-b * Q) := by
    intro x hx
    rw [← projectiveDeficit_eq_of_lift hU (hpoly hx) hF.differentiableOn hF0 hrep]
    exact hmean d hd b hb hbB f hf hmeanf x (norm_le_half_meanRadius_of_mem_two_mul hR.le hx)
  have hε : 0 ≤ C * Q ^ (6 * n) * Real.exp (-b * Q) := by positivity
  obtain ⟨G, hG0, hG, hGrep, hbound⟩ :=
    exists_controlled_lift_of_pointwise_deficit n hU hF hF0 hR hpoly hε hcontract hdeficit
  refine ⟨G, hG, hG0, ?_, ?_⟩
  · intro z hz
    exact (hGrep z hz).trans (hrep z (Chapter20CauchyGauge.ball_subset_domain n hR hpoly hz))
  · intro z hz
    refine (hbound z hz).trans_eq ?_
    change _ = gaugeConstant n * C * Q ^ (6 * n + 4) * Real.exp (-b * Q)
    rw [pow_add]
    ring

/-- **Lemma 20.3.** A single nonvanishing holomorphic lift obeys both bounds.
The dimension threshold is independent of the projective map. -/
theorem lemma_20_3 (n : ℕ) [NeZero n] {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        HasGaussianLift f (dimensionScale n d ^ 2)
          (min (C * dimensionScale n d ^ (6 * n + 4) * Real.exp (-b * dimensionScale n d))
            (Real.exp (-a * dimensionScale n d))) := by
  obtain ⟨C, hC, hlift⟩ := lemma_20_3_exact n (ha.trans hab)
  obtain ⟨d₀, hd₀, hbound⟩ := exists_dimension_threshold n
    (Nat.pos_of_ne_zero (NeZero.ne n)) C ((6 * n + 4 : ℕ) : ℝ) hab
  refine ⟨C, hC, d₀, hd₀, ?_⟩
  intro d hd f hf hmean
  have he := hbound d hd
  rw [Real.rpow_natCast] at he
  rw [min_eq_left he]
  exact hlift d (hd₀.trans hd) b (ha.trans hab) le_rfl f hf hmean

end
end SedenionicHopf.Chapter20ExactLift
