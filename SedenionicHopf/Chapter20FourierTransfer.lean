import SedenionicHopf.Chapter20LocalGap
import SedenionicHopf.CapacityRate
import SedenionicHopf.GaussianFourierCertificate

/-!
# Theorem 20.5 on the projective density gap

The same correction works for the local bound at every center and for
the supremum over all entire contractive maps. The outer supremum and
inner upper limit are those in the definition of the projective capacity.
The proofs do not require an optimizer, evenness or radial symmetry.
-/

namespace SedenionicHopf.Chapter20FourierTransfer

open Filter Metric MeasureTheory
open EuclideanWirtinger UniformProjectiveChart ExponentialAbsorption
  Chapter20MeanGeometry ProjectiveCapacity Chapter20LocalGap FourierTestMargin
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n]

/-- Explicit choice of the coefficient of the correction in Theorem 20.5.
The threshold can depend on the test, even with its exponent fixed. -/
theorem eventually_capacity_bound {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∀ᶠ d : ℕ in atTop, let Q := dimensionScale n d
      0 < 1 - capacity n d ∧ -Real.log (1 - capacity n d) ≤
        exponent a * Q + correction n (exponent a) * Real.sqrt (Q * Real.log Q) := by
  filter_upwards [eventually_local_gap ha h0 haReal haSign, eventually_gt_atTop (0 : ℕ)]
    with d hlocal hd
  have hQ := dimensionScale_pos n hd
  have hA := bound_pos (exponent_pos ha h0) (correction_pos n (exponent a)) hQ
  have hL := mul_pos (meanRadiusFactor_pos (Nat.pos_of_ne_zero (NeZero.ne n))) (pow_pos hQ 2)
  exact capacity_le_of_local n d hA.le hL (fun f hf c => (hlocal f hf c).le)

/-- **Theorem 20.5.** The dimension threshold precedes both the projective
map and the ball center. A single bound controls the capacity and the
mean deficit on every ball of radius 10√n Q². -/
theorem theorem_20_5 {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      let Q := dimensionScale n d
      let B := exponent a
      let A := B * Q + (1 + Real.sqrt (4 * (B + 1) * (7 * (n : ℝ) + 8))) *
        Real.sqrt (Q * Real.log Q)
      0 < 1 - capacity n d ∧ -Real.log (1 - capacity n d) ≤ A ∧
        ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
          (∀ x, HasContractiveMetricAt f x) → ∀ c : Source n,
          Real.exp (-A) < meanDeficitAt f c (10 * Real.sqrt (n : ℝ) * Q ^ 2) := by
  have both := (eventually_capacity_bound ha h0 haReal haSign).and
    (eventually_local_gap ha h0 haReal haSign)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp both
  refine ⟨max 1 d₀, le_max_left _ _, ?_⟩
  intro d hd
  obtain ⟨hc, hl⟩ := hd₀ d ((le_max_right _ _).trans hd)
  dsimp only
  rw [← correction_eq]
  exact ⟨hc.1, hc.2, hl⟩

/-- The normalized limsup is bounded by the exponent of each test. -/
theorem rate_le_exponent {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    0 ≤ CapacityRate.rate n ∧ CapacityRate.rate n ≤ exponent a := by
  have h := eventually_capacity_bound ha h0 haReal haSign
  exact ⟨CapacityRate.rate_nonneg n h, CapacityRate.rate_le n h⟩

/-- The exponent of the explicit elementary Gaussian test. -/
def elementaryExponent (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2

/-- Unconditional upper bound in each positive source dimension. -/
theorem elementary_capacity_bound (n : ℕ) [NeZero n] :
    ∀ᶠ d : ℕ in atTop, let Q := dimensionScale n d
      0 < 1 - capacity n d ∧ -Real.log (1 - capacity n d) ≤
        elementaryExponent n * Q + correction n (elementaryExponent n) *
          Real.sqrt (Q * Real.log Q) := by
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  obtain ⟨a, hreal, _, ha, _, h0, hs, he⟩ := GaussianFourierCertificate.exists_elementary_certificate
    n (Nat.pos_of_ne_zero (NeZero.ne n)) hdim
  have h := eventually_capacity_bound ha h0 hreal hs
  change exponent a = elementaryExponent n at he
  rwa [he] at h

/-- The elementary test gives the stated limiting constant without a
hypothesis on a Fourier certificate. -/
theorem elementary_rate (n : ℕ) [NeZero n] :
    0 ≤ CapacityRate.rate n ∧ CapacityRate.rate n ≤ ((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2 :=
  ⟨CapacityRate.rate_nonneg n (elementary_capacity_bound n),
    CapacityRate.rate_le n (elementary_capacity_bound n)⟩

/-- Planar specialization of the elementary bound. -/
theorem planar_rate : CapacityRate.rate 1 ≤ 2 := by
  have h := (elementary_rate 1).2
  norm_num [Real.rpow_two] at h
  exact h

end
end SedenionicHopf.Chapter20FourierTransfer
