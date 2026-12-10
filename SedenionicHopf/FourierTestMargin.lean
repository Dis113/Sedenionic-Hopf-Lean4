import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.FourierMargin
import SedenionicHopf.LocalFourierObstruction

/-!
# Numerical separation for a Fourier test in actual target dimension

The exponent is computed from the values of the test and its Fourier
transform at zero. The target scale satisfies Q^n = d, so the strict
comparison uses precisely the scalar factor in the projector inequality.
-/

namespace SedenionicHopf.FourierTestMargin

open Filter MeasureTheory Metric
open EuclideanWirtinger ExponentialAbsorption
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

/-- The Fourier-test exponent B(a) of Theorem 20.5. -/
def exponent (a : SchwartzMap (Source n) ℂ) : ℝ :=
  Real.pi / 2 * ((a 0).re / (𝓕 a 0).re) ^ (1 / (n : ℝ))

theorem exponent_pos {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    0 < exponent a :=
  mul_pos (div_pos Real.pi_pos (by norm_num))
    (Real.rpow_pos_of_pos (div_pos (FourierPositive.origin_pos ha h0) h0) _)

private theorem exponent_eq [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    (2 * exponent a / Real.pi) ^ n * (𝓕 a 0).re = (a 0).re := by
  have hc : 2 * exponent a / Real.pi =
      ((a 0).re / (𝓕 a 0).re) ^ ((n : ℝ)⁻¹) := by
    rw [exponent, one_div]
    field_simp [Real.pi_ne_zero]
  rw [hc, Real.rpow_inv_natCast_pow (div_nonneg (FourierPositive.origin_nonneg ha) h0.le)
    (NeZero.ne n), div_mul_cancel₀ _ h0.ne']

/-- For a fixed Fourier-positive test, the comparison is strict for
all sufficiently large target dimensions, independently of the map. -/
theorem eventually_test_margin [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    ∀ᶠ d : ℕ in Filter.atTop, let Q := dimensionScale n d
      let R := FourierMargin.radius (exponent a) Q
      (a 0).re * (1 + (Q ^ (n + 3))⁻¹ * (R ^ (2 * n) * volume.real (ball (0 : Source n) 1))) <
        (R ^ (2 * n) / (d : ℝ)) * ((𝓕 a 0).re - (((2 * n : ℕ) : ℝ) * R / (Q ^ 2 / 4)) *
          LocalFourierObstruction.firstMoment a) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hV : 0 ≤ volume.real (ball (0 : Source n) 1) := measureReal_nonneg
  have he := FourierMargin.eventually_margin n hn (FourierPositive.origin_pos ha h0)
    h0 (exponent_pos ha h0) (LocalFourierObstruction.firstMoment_nonneg a) hV (exponent_eq ha h0)
  filter_upwards [(tendsto_dimensionScale n hn).eventually he] with d hd
  have hdQ : dimensionScale n d ^ n = (d : ℝ) := by
    rw [dimensionScale, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (NeZero.ne n)]
  dsimp only at hd
  rw [hdQ] at hd
  exact hd

end
end SedenionicHopf.FourierTestMargin
