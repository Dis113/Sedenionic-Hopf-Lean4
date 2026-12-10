import SedenionicHopf.Chapter20SlopeEnergy
import SedenionicHopf.Chapter20Localization

/-!
# The spectral bound at the Gaussian center of a projective map

Work directly with the normalized quadratic error of a map on B(Q³).
For a single choice of center and local representative, retain the
weighted metric upper bound, the linearization at any prescribed
polynomial order and the Fourier energy lower bound on the expanded
annulus. This stops before the commutator estimate.
-/

namespace SedenionicHopf.Chapter20CenteredEnergy

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput Chapter20WindowLift Chapter20Localization
  GaussianWindowCenter GaussianWindowNorms SlopeIntegral
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
  {r : ℝ → ℝ} {κ : ℝ}

omit [NeZero n] in
private theorem mean_eq (g : Source n → ℝ) (R : ℝ) :
    pMean g 2 R = Real.sqrt ((∫ x in ball (0 : Source n) R, g x ^ 2) /
      volume.real (ball (0 : Source n) R)) := by
  simp only [pMean, Real.rpow_two, Real.sqrt_eq_rpow, one_div]

/-- Spectral stage of Theorem 20.11, on the input domain in the manuscript. -/
theorem centered (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let T := Q ^ 2
      let U := ball (0 : Source n) (Q ^ 3)
      let E := Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U)
      let S := width κ Q
      let R := Real.sqrt (squaredLength a * Q + 1 / π)
      let B := exponent a
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      E ≤ A * Q * Real.exp (-B * Q) →
      ∃ c : Source n, Window (hs f) 2 Q S c ∧
        (∫ y in ball (0 : Source n) T, W S y ^ 2 * hs f (c + y) ^ 2) ≤
          (1 + 80 * n * Real.sqrt (n : ℝ) / Q) * (S ^ 2 / 2) ^ n * E ^ 2 ∧
        ∃ G : Source n → Source d, ∃ hg : Good T
            (C * Q ^ (1 + 2 * n + 6 * n + 4) * Real.exp (-B * Q)) G,
          (∀ y (hy : y ∈ ball (0 : Source n) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f (c + y)) ∧
          Linearized Q S B j G ∧
          (2 * n * r 0 / (-deriv r 1) - D / Q) * R ^ 4 * Real.exp (-2 * B * Q) ≤
            energy T S R G := by
  obtain ⟨D,hD,he⟩ := Chapter20SlopeEnergy.energy_lower ha h0 har hsign hrad h1 hd hκ hr
  have hB := exponent_pos ha h0
  refine ⟨D,hD,fun A => ?_⟩
  obtain ⟨C,hC,hw⟩ := Chapter20WindowLift.uniform n A hB
  refine ⟨C,hC,fun j => ?_⟩
  let p := 1 + 2 * n + 6 * n + 4
  have hq := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  filter_upwards [he C hC.le p,hq.eventually (hw 1),
    hq.eventually (linear33 n C p j hB hκ hr)] with d henergy hcenter hlin
  intro f Q T U E S R B hf hi hmean
  have hp : 0 < Q := zero_lt_one.trans_le hlin.1
  have hS : 0 < S := zero_lt_one.trans_le hlin.2.1
  have hμ := length_pos ha h0
  have hR : 0 < R := by unfold R; positivity
  have hr' : R ^ 2 = squaredLength a * Q + 1 / π := Real.sq_sqrt (by positivity)
  obtain ⟨c,hc,⟨G,hG,hn,hrep,hv⟩,_⟩ :=
    hcenter f (h := hs f) (p := 2) hS (by norm_num) hf (Or.inl ⟨rfl,rfl⟩)
      (by simpa only [Real.rpow_two] using hi)
      (by rw [mean_eq, pow_one]; exact hmean)
  have hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G := ⟨hG,hn,hv⟩
  refine ⟨c,hc,?_,G,hg,hrep,hlin.2.2.2 G hg,henergy G R hg hR hr'⟩
  simpa only [Real.rpow_two, mean_eq, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_pow, one_mul] using hc.weighted

end
end SedenionicHopf.Chapter20CenteredEnergy
