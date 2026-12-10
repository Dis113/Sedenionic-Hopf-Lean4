import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.GlobalProjectiveLift
import SedenionicHopf.Chapter20ExponentialGauge

/-!
# The main conclusion of Lemma 20.3 from the original projective hypotheses

The actual mean deficit supplies a uniform pointwise estimate at an
intermediate exponential rate. The initial analytic lift is constructed,
and the actual Cauchy gauge absorbs its remaining polynomial factor into
the requested strictly smaller rate. No global lift, pointwise deficit,
Taylor bound, or output approximation is assumed.

The additional exact-rate polynomial-loss sentence in the manuscript is
stronger and is not asserted by this theorem.
-/

namespace SedenionicHopf.Chapter20NearlyFlatLift

open Complex Metric Set
open EuclideanWirtinger ProjectedCovector ExponentialAbsorption
  UniformProjectiveChart ProjectiveMetric Chapter20MeanGeometry Chapter20MeanDeficit

noncomputable section

/-- A nonzero holomorphic homogeneous lift of the original projective
map with the specified Gaussian logarithmic-norm error on the actual
Euclidean ball. -/
def HasGaussianLift {n d : ℕ}
    (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))) (R ε : ℝ) : Prop :=
  ∃ G : Source n → EuclideanSpace ℂ (Fin d), DifferentiableOn ℂ G (ball 0 R) ∧
    ∃ hG : ∀ z ∈ ball (0 : Source n) R, G z ≠ 0,
      (∀ z (hz : z ∈ ball (0 : Source n) R), Projectivization.mk ℂ (G z) (hG z hz) = f z) ∧
      ∀ z ∈ ball (0 : Source n) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ ε

/-- **Lemma 20.3, main conclusion.** For every `0 < a < b`, one target
dimension threshold works for all actual holomorphic contractive
projective maps satisfying the original mean-deficit condition.
The initial analytic homogeneous lift and the pointwise deficit estimate
are both proved constructions, not hypotheses of this theorem. -/
theorem lemma_20_3_main (n : ℕ) [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        HasGaussianLift f (dimensionScale n d ^ 2)
          (Real.exp (-a * dimensionScale n d)) := by
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc : 0 < c := ha.trans hac
  obtain ⟨d₁, hd₁, hmean⟩ := Chapter20MeanDeficit.exists_uniform_dimension_threshold n hc hcb
  obtain ⟨d₂, hd₂, hgauge⟩ :=
    Chapter20ExponentialGauge.exists_uniform_dimension_threshold n 1 0 (by norm_num) hac
  refine ⟨max d₁ d₂, hd₁.trans (le_max_left _ _), ?_⟩
  intro d hd f hf hmeanf
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one
    (hd₂.trans ((le_max_right d₁ d₂).trans hd))
  have hQ : 0 < dimensionScale n d := dimensionScale_pos n hdpos
  have hR : 0 < dimensionScale n d ^ 2 := pow_pos hQ 2
  obtain ⟨U, hU, hpoly, F, hF, hF0, hrep⟩ :=
    GlobalProjectiveLift.exists_analytic_lift_on_euclideanClosedPolydisk n hf
      (2 * dimensionScale n d ^ 2)
  have hcontract : ∀ x ∈ euclideanClosedPolydisk n (2 * dimensionScale n d ^ 2),
      ∀ u : Source n, DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2 := by
    intro x hx
    exact (hasContractiveMetricAt_iff_of_lift hU (hpoly hx) hF.differentiableOn hF0 hrep).mp (hf x)
  have hdeficit : ∀ x ∈ euclideanClosedPolydisk n (2 * dimensionScale n d ^ 2),
      1 - HermitianTraceBound.energyDensity F x ≤
        1 * dimensionScale n d ^ (0 : ℝ) * Real.exp (-c * dimensionScale n d) := by
    intro x hx
    rw [← projectiveDeficit_eq_of_lift hU (hpoly hx) hF.differentiableOn hF0 hrep]
    simpa only [Real.rpow_zero, mul_one, one_mul] using
      hmean d ((le_max_left d₁ d₂).trans hd) f hf hmeanf x
        (norm_le_half_meanRadius_of_mem_two_mul hR.le hx)
  obtain ⟨G, hG, _hFball, hG0, hGrep, hbound⟩ :=
    hgauge d ((le_max_right d₁ d₂).trans hd) U hU F hF hF0 hpoly hcontract hdeficit
  refine ⟨G, hG, hG0, ?_, hbound⟩
  intro z hz
  exact (hGrep z hz).trans (hrep z (Chapter20CauchyGauge.ball_subset_domain n hR hpoly hz))

end
end SedenionicHopf.Chapter20NearlyFlatLift
