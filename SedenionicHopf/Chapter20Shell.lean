import SedenionicHopf.ShellCost
import SedenionicHopf.ShellRadial

/-!
# Lemma 20.10: frequency cost at the sign change

The radial integral is the positive part of the profile times the
exponentially weighted squared transform of the actual trace. The
bound is uniform over every admissible local lift. We also derive
the result directly from each input condition of Lemma 20.8.
-/

namespace SedenionicHopf.Chapter20Shell

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  LocalMetricInput MetricDiscrepancy FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
  {r : ℝ → ℝ} {κ t : ℝ}

/-- **Lemma 20.10.** For any positive offset the same constant works
for all prescribed polynomial losses. Only the dimension threshold
depends on those losses. The weaker sufficient rate condition follows
from the paper's choice of κ by WindowDecay.rate_of_window. -/
theorem lemma_20_10 (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) (ht : 0 < t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ (G : Source n → Source d) (R : ℝ), let Q := dimensionScale n d
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-exponent a * Q)) G →
      0 < R → R ^ 2 = squaredLength a * Q + t →
      (n * r 0 * t - L / Q) / R ^ 2 ≤
        ShellRadial.mass r (Q ^ 2) (width κ Q) R G := by
  obtain ⟨L,hL,h⟩ := ShellCost.dimension ha h0 har hsign hκ hr ht.le
  have he : (a 0).re = r 0 := by simpa only [norm_zero] using hrad 0
  refine ⟨L,hL,fun C hC p => ?_⟩
  filter_upwards [h C hC p] with d hd
  intro G R Q hg hR hr'
  rw [← ShellRadial.eq_mass r hrad _ _ hR, ← he]
  exact hd G R hg hR hr'

/-- Apply the shell bound to the local representative furnished by
Lemma 20.8 itself. The input map is only assumed holomorphic on U.
The lift is chosen before R and works for all radii at this offset. -/
theorem projective (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖)
    (hκ : 0 < κ) (hr : 2 * exponent a + 1 < π / (16 * κ ^ 2)) (ht : 0 < t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      let B := exponent a
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → Hypothesis f U (A * Q ^ p * Real.exp (-B * Q)) →
      (∀ x ∈ ball (0 : Source n) (Q ^ 2), hs f x ≤ C * Q ^ (p + 6 * n) * Real.exp (-B * Q)) ∧
      ∃ G : Source n → Source d, ∃ hg : Good (Q ^ 2)
          (C * Q ^ (p + 6 * n + 4) * Real.exp (-B * Q)) G,
        (∀ x (hx : x ∈ ball (0 : Source n) (Q ^ 2)),
          Projectivization.mk ℂ (G x) (hg.2.1 x hx) = f x) ∧
        ∀ R : ℝ, 0 < R → R ^ 2 = squaredLength a * Q + t →
          (n * r 0 * t - L / Q) / R ^ 2 ≤ ShellRadial.mass r (Q ^ 2) (width κ Q) R G := by
  obtain ⟨L,hL,hsh⟩ := lemma_20_10 ha h0 har hsign hrad hκ (rate_of_window hκ hr) ht
  refine ⟨L,hL,fun A => ?_⟩
  obtain ⟨C,hC,hred⟩ := Chapter20LocalReduction.lemma_20_8 n A (exponent_pos ha h0)
  refine ⟨C,hC,fun p => ?_⟩
  filter_upwards [hred p,hsh C hC.le (p + 6 * n + 4)] with d hd h
  intro f Q U B hf hinput
  obtain ⟨⟨G,hG,hn,hrep,hv⟩,hm⟩ := hd f hf hinput
  have hg : Good (Q ^ 2) (C * Q ^ (p + 6 * n + 4) * Real.exp (-B * Q)) G :=
    ⟨hG,hn,hv⟩
  exact ⟨hm,G,hg,hrep,fun R => h G R hg⟩

end
end SedenionicHopf.Chapter20Shell
