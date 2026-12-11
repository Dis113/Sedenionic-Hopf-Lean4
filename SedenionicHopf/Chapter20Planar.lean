import SedenionicHopf.Chapter20GlobalMass
import SedenionicHopf.Chapter20LocalCap
import SedenionicHopf.Chapter20SharpRates
import SedenionicHopf.Chapter20FourierTransfer

/-!
# Theorem 20.14. An intermediate planar mean deficit bound

Both spectral estimates hold for the common lift. The capacity gap
and all local means have the same lower bound. The sharp numerical
specialization takes a planar Fourier test as an explicit argument.
-/

namespace SedenionicHopf.Chapter20Planar

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  UniformProjectiveChart ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity
  FourierPositive FourierTestMargin ShellScales
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- **Theorem 20.14.** The conclusion holds for every admissible real
planar test, with no radiality assumption. -/
theorem theorem_20_14 {a : SchwartzMap (Source 1) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * Q^((3:ℝ)/4) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale hB
  exact Chapter20RestrictionTransfer.of_cap_and_mass ha h0 har hsign hκ hr
    (fun C _ => Chapter20LocalCap.localCap hB hκ hμ C)
    (fun C _ => Chapter20GlobalMass.globalMass hB hκ hμ C)

/-- The sharp planar input in Theorem 20.1 gives the exponent π/√3. -/
theorem sharp (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * Q^((3:ℝ)/4) * Real.exp (-(π / √3) * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  obtain ⟨a,ha,h0,har,hsign,he⟩ := ht
  have hb : exponent a = π / √3 := by
    rw [exponent, he, mul_div_cancel_right₀ _ h0.ne']
    norm_num
    ring
  simpa only [hb] using theorem_20_14 ha h0 har hsign

/-- The explicit Gaussian certificate gives the exponent 2 unconditionally. -/
theorem elementary :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * Q^((3:ℝ)/4) * Real.exp (-2 * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  have hdim : Module.finrank ℝ (Source 1) = 2 * 1 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 1)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  obtain ⟨a,har,_,ha,_,h0,hsign,he⟩ :=
    GaussianFourierCertificate.exists_elementary_certificate 1 (by decide) hdim
  change exponent a = Chapter20FourierTransfer.elementaryExponent 1 at he
  norm_num [Chapter20FourierTransfer.elementaryExponent, Real.rpow_two] at he
  simpa only [he] using theorem_20_14 ha h0 har hsign

end
end SedenionicHopf.Chapter20Planar
