import SedenionicHopf.DampUniform
import SedenionicHopf.Chapter20DampAbsolute
import SedenionicHopf.DampSharp
import SedenionicHopf.Chapter20Planar

/-!
# Theorem 20.17 of version 4.15. Planar mean deficit up to logarithmic factors
-/

namespace SedenionicHopf.Chapter20Damping

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  UniformProjectiveChart ProjectiveHolomorphic ProjectiveMetric Chapter20MeanDeficit
  ProjectiveCapacity FourierPositive FourierTestMargin ShellScales
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {a : SchwartzMap (Source 1) ℂ}

private theorem parameters (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) :
    ∃ κ : ℝ, 0 < κ ∧ exponent a < π / (32 * κ ^ 2) ∧
      ∀ C : ℝ, 0 < C → DampSum.Bands (exponent a) κ (squaredLength a) C := by
  have hB := exponent_pos ha h0
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale hB
  exact ⟨κ,hκ,hr,fun C _ => DampUniform.bands hB hκ (length_pos ha h0) C⟩

/-- **Theorem 20.17**, equation (dampfinal34). The absolute mean on
every open disk is an extended nonnegative integral, including maps
with infinite total error near the boundary. -/
theorem theorem_20_17 (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasHolomorphicLiftAt f y) →
        ENNReal.ofReal δ ≤
          (∫⁻ y in ball z (Q^3), ENNReal.ofReal |projectiveDeficit f y|) /
          volume (ball z (Q^3)) := by
  obtain ⟨κ,hκ,hr,h⟩ := parameters ha h0
  exact Chapter20DampAbsolute.extended ha h0 har hsign hκ hr h

/-- The same result in real-valued notation when the error is integrable. -/
theorem absolute (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasHolomorphicLiftAt f y) →
        IntegrableOn (fun y => |projectiveDeficit f y|) (ball z (Q^3)) →
        δ ≤ (∫ y in ball z (Q^3), |projectiveDeficit f y|) / volume.real (ball z (Q^3)) := by
  obtain ⟨κ,hκ,hr,h⟩ := parameters ha h0
  exact Chapter20DampAbsolute.of_bands ha h0 har hsign hκ hr h

/-- The contractive case with a common constant for the local mean
and the capacity gap. -/
theorem gap (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  obtain ⟨κ,hκ,hr,h⟩ := parameters ha h0
  exact Chapter20DampTransfer.of_bands ha h0 har hsign hκ hr h

/-- A concrete capacity estimate using the elementary Gaussian test. -/
theorem elementary :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-2 * Q) ≤ 1 - capacity 1 d := by
  obtain ⟨a,har,_,ha,_,h0,hsign,he⟩ :=
    GaussianFourierCertificate.exists_elementary_certificate 1 (by decide) (BargmannInput.dim 1)
  change exponent a = Chapter20FourierTransfer.elementaryExponent 1 at he
  norm_num [Chapter20FourierTransfer.elementaryExponent, Real.rpow_two] at he
  obtain ⟨c,hc,h⟩ := gap ha h0 har hsign
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with d hd
  simpa only [he] using hd.1

/-- Equation (second34). The only external input is the sharp planar
Fourier test. The upper estimate for the gap comes from Proposition 20.7. -/
theorem second34 (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      |-Real.log (1 - capacity 1 d) - (π / √3 * d - Real.log d)| ≤
        C * Real.log (Real.log d) := by
  obtain ⟨g,hg,h0,har,hsign,he⟩ := ht
  have hb : exponent g = π / √3 := by
    rw [exponent, he, mul_div_cancel_right₀ _ h0.ne']
    norm_num
    ring
  obtain ⟨c,hc,h⟩ := gap hg h0 har hsign
  apply DampSharp.second34 hc
  filter_upwards [h] with d hd
  simpa only [hb] using hd.1

end
end SedenionicHopf.Chapter20Damping
