import SedenionicHopf.MeanEnvelope

/-!
# The two estimates on a common lift in Theorem 20.13

Choose the center by the first moment of the original contractive map.
The lift on this translated ball supplies both the physical L¹ estimate
and the lower bound for the deconvolved spectral moment at offset one.
No symmetry of the Fourier test is assumed.
-/

namespace SedenionicHopf.Chapter20FirstMoment

open Filter MeasureTheory Metric EuclideanWirtinger UniformProjectiveChart
  Chapter20MeanDeficit FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput MeanRemainder
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {κ : ℝ}

/-- The center, the lift, and the two estimates for the same spectrum.
The constants are fixed before the polynomial saving j. -/
theorem centered (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ C A D c : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ D ∧ 0 < c ∧
    ∀ j : ℕ, ∀ᶠ d : ℕ in atTop, ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let S := width κ Q
      let T := Q ^ 2
      let E := Real.exp (-exponent a * Q)
      let V := (S ^ 2 / 2) ^ n
      let R := Real.sqrt (squaredLength a * Q + 1)
      (∀ z ∈ ball (0 : Source n) (Q ^ 3), HasContractiveMetricAt f z) →
      meanDeficit f (Q ^ 3) ≤ Q ^ (3 / 2 - (n : ℝ)) * E →
      ∃ (z : Source n) (G : Source n → Source d),
        ∃ hg : Good T (C * Q ^ (2 + 2 * n + 6 * n + 4) * E) G,
          (∀ y (hy : y ∈ ball (0 : Source n) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f (z + y)) ∧
          c * V ≤ MeanShell.mass T S R G ∧
          ∃ Φ : Source n → ℂ, Integrable Φ ∧ 𝓕 Φ = spectrum T S R G ∧
            (∫ y, ‖Φ y‖) ≤ A * V * meanDeficit f (Q ^ 3) + D * ((Q⁻¹) ^ j * E) := by
  obtain ⟨C,A,D,c,hC,hA,hD,hc,h⟩ := MeanEnvelope.centered ha h0 har hsign hκ hr
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨C,A,D,c,hC,hA,hD,hc,fun j => ?_⟩
  filter_upwards [h j, ht.eventually (eventually_ge_atTop (1 : ℝ))] with d hd hQ
  intro f Q S T E V R hf hm
  exact hd f hf (hm.trans (mul_le_mul_of_nonneg_right (MeanCenter.scale_le n hQ)
    (show 0 ≤ E from (Real.exp_pos _).le)))

end
end SedenionicHopf.Chapter20FirstMoment
