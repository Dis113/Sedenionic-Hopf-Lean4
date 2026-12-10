import SedenionicHopf.Chapter20PointwiseGauge
import SedenionicHopf.ExponentialAbsorption

/-!
# Uniform exponential normalization from a pointwise metric deficit

The dimension threshold is chosen before the analytic lift and its
domain. Thus a common polynomial-exponential pointwise deficit bound
gives the Gaussian normalization conclusion of Lemma 20.3 uniformly in
the lift, once that lift is supplied. The missing global-lift construction
and mean-to-pointwise deficit estimate are not assumed to be proved here.
-/

namespace SedenionicHopf.Chapter20ExponentialGauge

open Complex Metric Set
open EuclideanWirtinger ProjectedCovector Chapter20CauchyGauge
open Chapter20PointwiseGauge HermitianTraceBound ExponentialAbsorption

noncomputable section

section Normalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A nonzero holomorphic lift representing the same projective map,
with a specified uniform Gaussian logarithmic-norm error on the ball. -/
def HasGaussianNormalization {n : ℕ} (F : Source n → E) (R δ : ℝ) : Prop :=
  ∃ G : Source n → E, DifferentiableOn ℂ G (ball 0 R) ∧
    ∃ hF : ∀ z ∈ ball (0 : Source n) R, F z ≠ 0,
    ∃ hG : ∀ z ∈ ball (0 : Source n) R, G z ≠ 0,
      (∀ z (hz : z ∈ ball (0 : Source n) R),
        Projectivization.mk ℂ (G z) (hG z hz) = Projectivization.mk ℂ (F z) (hF z hz)) ∧
      ∀ z ∈ ball (0 : Source n) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ δ

theorem hasGaussianNormalization_mono {n : ℕ} {F : Source n → E} {R δ ε : ℝ}
    (h : HasGaussianNormalization F R δ) (hδε : δ ≤ ε) :
    HasGaussianNormalization F R ε := by
  obtain ⟨G, hG, hF0, hG0, hproj, hbound⟩ := h
  exact ⟨G, hG, hF0, hG0, hproj, fun z hz => (hbound z hz).trans hδε⟩

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- A direct packaging of the constructed pointwise-deficit normalization. -/
theorem hasGaussianNormalization_of_pointwise_deficit
    (n : ℕ) [NeZero n] {U : Set (Source n)} (hU : IsOpen U)
    {F : Source n → E} (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ x ∈ U, F x ≠ 0)
    {R ε : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U)
    (hε : 0 ≤ ε)
    (hcontract : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ u : Source n,
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2)
    (hdeficit : ∀ x ∈ euclideanClosedPolydisk n (2 * R), 1 - energyDensity F x ≤ ε) :
    HasGaussianNormalization F R (gaugeConstant n * R ^ 2 * ε) := by
  obtain ⟨G, hG0, hG, hproj, hbound⟩ :=
    exists_controlled_lift_of_pointwise_deficit n hU hF h0 hR hpoly hε hcontract hdeficit
  exact ⟨G, hG, (fun z hz => h0 z (ball_subset_domain n hR hpoly hz)),
    hG0, hproj, hbound⟩

end Normalization

/-- The pointwise-lift version of the exponential conclusion in Lemma 20.3.
The natural threshold depends only on `n,C,s,a,b`; the domain and actual
finite-dimensional homogeneous lift are quantified after that threshold.
No output field, output error identity or asymptotic inequality is supplied. -/
theorem exists_uniform_dimension_threshold (n : ℕ) [NeZero n]
    (C s : ℝ) (hC : 0 ≤ C) {a b : ℝ} (hab : a < b) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      ∀ (U : Set (Source n)) (_hU : IsOpen U)
        (F : Source n → EuclideanSpace ℂ (Fin d)),
        AnalyticOnNhd ℂ F U → (∀ x ∈ U, F x ≠ 0) →
        euclideanClosedPolydisk n (2 * dimensionScale n d ^ 2) ⊆ U →
        (∀ x ∈ euclideanClosedPolydisk n (2 * dimensionScale n d ^ 2), ∀ u : Source n,
          DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2) →
        (∀ x ∈ euclideanClosedPolydisk n (2 * dimensionScale n d ^ 2),
          1 - energyDensity F x ≤
            C * dimensionScale n d ^ s * Real.exp (-b * dimensionScale n d)) →
        HasGaussianNormalization F (dimensionScale n d ^ 2)
          (Real.exp (-a * dimensionScale n d)) := by
  obtain ⟨d₀, hd₀, hAbsorb⟩ := exists_dimension_threshold n
    (Nat.pos_of_ne_zero (NeZero.ne n)) (gaugeConstant n * C) (s + 4) hab
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd U hU F hF h0 hpoly hcontract hdeficit
  have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (hd₀.trans hd)
  have hQ : 0 < dimensionScale n d := dimensionScale_pos n hdpos
  have hR : 0 < dimensionScale n d ^ 2 := pow_pos hQ 2
  have hε : 0 ≤ C * dimensionScale n d ^ s * Real.exp (-b * dimensionScale n d) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hQ.le _)) (Real.exp_pos _).le
  have hN := hasGaussianNormalization_of_pointwise_deficit
    n hU hF h0 hR hpoly hε hcontract hdeficit
  apply hasGaussianNormalization_mono hN
  have hprod : gaugeConstant n * (dimensionScale n d ^ 2) ^ 2 *
        (C * dimensionScale n d ^ s * Real.exp (-b * dimensionScale n d)) =
      (gaugeConstant n * C) * dimensionScale n d ^ (s + 4) *
        Real.exp (-b * dimensionScale n d) := by
    have h4 : dimensionScale n d ^ (4 : ℝ) = dimensionScale n d ^ (4 : ℕ) := by norm_cast
    rw [Real.rpow_add hQ s 4, h4]
    ring
  rw [hprod]
  exact hAbsorb d hd

end
end SedenionicHopf.Chapter20ExponentialGauge
