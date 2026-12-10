import SedenionicHopf.ProjectiveDeficitTaylor
import SedenionicHopf.PolynomialMeanDecay
import SedenionicHopf.Chapter20MeanGeometry
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Uniform mean-to-pointwise deficit for the original projective map

For every strictly smaller exponential rate, the original mean condition
implies the actual pointwise deficit bound uniformly in the target
dimension and in the map. A single fixed Taylor order suffices for that
strict-rate conclusion. This module does not claim the additional
exact-rate polynomial-loss estimate in the manuscript.
-/

namespace SedenionicHopf.Chapter20MeanDeficit

open Set Metric MeasureTheory
open EuclideanWirtinger ProjectedCovector ExponentialAbsorption
  UniformProjectiveChart ProjectiveMetric ProjectiveDeficitTaylor Chapter20MeanGeometry

noncomputable section

local instance complexEuclideanMeasurableSpace (n : ℕ) :
    MeasurableSpace (Source n) := borel _

local instance complexEuclideanBorelSpace (n : ℕ) : BorelSpace (Source n) := ⟨rfl⟩

/-- The literal normalized Lebesgue integral of the intrinsic energy
deficit on the indicated Euclidean ball. -/
def meanDeficit {n d : ℕ}
    (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))) (T : ℝ) : ℝ :=
  (∫ y in ball (0 : Source n) T, projectiveDeficit f y) /
    volume.real (ball (0 : Source n) T)

/-- The dimension threshold is fixed before the actual target dimension
and original projective map. Local holomorphicity and contractivity
supply all the analytic estimates used in the mean-to-pointwise passage. -/
theorem exists_uniform_dimension_threshold (n : ℕ) [NeZero n]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        ∀ x : Source n, ‖x‖ ≤ (meanRadiusFactor n / 2) * dimensionScale n d ^ 2 →
          projectiveDeficit f x ≤ Real.exp (-a * dimensionScale n d) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨k, _hk, hthreshold⟩ :=
    PolynomialMeanDecay.exists_uniform_dimension_mean_decay_threshold
      (volume : Measure (Source n)) n hn (meanRadiusFactor n) (meanRadiusFactor_pos hn) ha hab
  obtain ⟨d₀, hd₀, hbound⟩ := hthreshold (deficitTaylorConstant k) deficitTaylorRadius
    (deficitTaylorConstant_nonneg k) deficitTaylorRadius_pos
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd f hf hmean
  exact hbound d hd (projectiveDeficit f)
    (continuous_projectiveDeficit (fun x => (hf x).hasHolomorphicLiftAt))
    (fun x => projectiveDeficit_nonneg (hf x)) hmean
    (fun x _ => exists_projectiveDeficit_powerSeries_bound hn hf x k)

/-- The actual deficit is exponentially small on the closed polydisk
of coordinate radius `3 Q²` required by the proof of Lemma 20.3. -/
theorem exists_uniform_polydisk_threshold (n : ℕ) [NeZero n]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        ∀ x ∈ euclideanClosedPolydisk n (3 * dimensionScale n d ^ 2),
          projectiveDeficit f x ≤ Real.exp (-a * dimensionScale n d) := by
  obtain ⟨d₀, hd₀, hbound⟩ := exists_uniform_dimension_threshold n ha hab
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd f hf hmean x hx
  exact hbound d hd f hf hmean x
    (norm_le_half_meanRadius_of_mem_closedPolydisk (sq_nonneg _) hx)

end
end SedenionicHopf.Chapter20MeanDeficit
