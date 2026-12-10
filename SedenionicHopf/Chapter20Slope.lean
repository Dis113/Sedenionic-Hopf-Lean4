import SedenionicHopf.Chapter20LocalSlope
import SedenionicHopf.QuadraticAverage
import SedenionicHopf.QuadraticBall

/-!
# Theorem 20.11 of version 4.15

The slope of a radial Fourier test controls the optimal quadratic cost.
The same constant gives a quantitative lower bound on every open ball
of radius Q³, even when the quadratic integral diverges at the boundary.
-/

namespace SedenionicHopf.Chapter20Slope

open Filter Metric EuclideanWirtinger ProjectiveHolomorphic FourierPositive
  FourierTestMargin ExponentialAbsorption ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {r : ℝ → ℝ}

/-- **Theorem 20.11.** The cost is the infimum over entire holomorphic
maps of the lower limit in the radius of the infimum over centers.
The dimension threshold for the local assertion precedes the choice
of both the ball and the map. -/
theorem theorem_20_11 (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0) :
    let L := π * squaredLength a * Real.sqrt (2 * n * r 0 / (-deriv r 1))
    let B := exponent a
    ENNReal.ofReal L ≤ liminf (fun d : ℕ =>
      let Q := dimensionScale n d
      QuadraticAverage.cost n d / ENNReal.ofReal (Q * Real.exp (-B * Q))) atTop ∧
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (c : Source n) (f : Source n → Projectivization ℂ (Source d)),
      let Q := dimensionScale n d
      (∀ x ∈ ball c (Q ^ 3), HasHolomorphicLiftAt f x) →
      ENNReal.ofReal ((L - F / Q) * Q * Real.exp (-B * Q)) ≤
        QuadraticBall.rms f c (Q ^ 3) := by
  intro L B
  obtain ⟨F,hF,h⟩ := Chapter20LocalSlope.local_lower ha h0 har hsign hrad h1 hd
  refine ⟨QuadraticAverage.global_lower n L F B h,F,hF,?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with d hl hd'
  intro c f Q hf
  exact QuadraticBall.lower (pow_pos (dimensionScale_pos n hd') 3) hl f c hf

end
end SedenionicHopf.Chapter20Slope
