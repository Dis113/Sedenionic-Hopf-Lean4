import SedenionicHopf.Chapter20FirstMoment
import SedenionicHopf.Chapter20LocalSlope
import SedenionicHopf.MeanPairLower
import SedenionicHopf.MeanPairUpper
import SedenionicHopf.MeanScalarTransfer

/-!
# Theorem 20.13. Refined transfer for the first moment

A single centered lift supplies the spectral mass and physical L¹ bound.
Pairing it against the thin-shell inverse transform yields the polynomial
prefactor on a ball. Translation and averaging give the same lower bound
on the deficit of the capacity. The test need not be radial.
-/

namespace SedenionicHopf.Chapter20Mean

open MeasureTheory Metric Filter EuclideanWirtinger UniformProjectiveChart
  ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {a : SchwartzMap (Source n) ℂ}

private theorem mean_nonneg {d : ℕ} {L : ℝ} {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x ∈ ball (0 : Source n) L, HasContractiveMetricAt f x) :
    0 ≤ meanDeficit f L := by
  refine div_nonneg (integral_nonneg_of_ae ?_) measureReal_nonneg
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact projectiveDeficit_nonneg (hf x hx)

variable [NeZero n]

/-- A common threshold for all contractive maps on the input ball. -/
theorem local_lower (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      ∀ f : Source n → Projectivization ℂ (Source d),
        (∀ x ∈ ball (0 : Source n) (Q ^ 3), HasContractiveMetricAt f x) →
        c * Q ^ (3/2 - (n : ℝ)) * Real.exp (-exponent a * Q) ≤ meanDeficit f (Q ^ 3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale hB
  obtain ⟨C,A,D,c,hC,hA,hD,hc,hcenter⟩ :=
    Chapter20FirstMoment.centered ha h0 har hsign hκ hr
  let p := 2 + 2 * n + 6 * n + 4
  obtain ⟨K,hK,hdual⟩ := Chapter20Dual.dual33 n hB hκ hμ C p
  obtain ⟨b,hb,hlow⟩ := MeanPairLower.lower n hB hκ hμ (exponent_eq a) hc
  obtain ⟨c',hc',hc₁,hsc⟩ := MeanScalarTransfer.lower n hB hκ hμ hb hK hA hD
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨c',hc',?_⟩
  filter_upwards [hcenter (2*n), ht.eventually hdual, ht.eventually hlow,
    ht.eventually hsc, ht.eventually (width_large hκ), ht.eventually (eventually_gt_atTop (0 : ℝ)),
    ht.eventually (eventually_pow_mul_exp_le C p hB)] with d h₁ h₂ h₃ h₄ hS hQ hε
  intro Q f hf
  let R := Real.sqrt (squaredLength a * Q + 1)
  let E := Real.exp (-exponent a * Q)
  have hp : 0 < Q := hQ
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (mul_nonneg hμ.le hp.le))
  by_cases hm : meanDeficit f (Q ^ 3) ≤ Q ^ (3/2 - (n : ℝ)) * E
  · obtain ⟨z,G,hg,_,hshell,Φ,hi,he,hL⟩ := h₁ f hf hm
    simp only [neg_zero,zero_mul,Real.exp_zero] at hε
    have hspec := h₃ hg hε hshell
    have hu := MeanPairUpper.upper hR hS hg hε hi he (h₂ hg)
    apply h₄ _ (mean_nonneg hf)
    refine hspec.trans (hu.trans (mul_le_mul_of_nonneg_left hL ?_))
    exact mul_nonneg hK.le (pow_nonneg (zero_le_one.trans hR) _)
  · rw [mul_assoc]
    exact (mul_le_of_le_one_left (by unfold E; positivity : 0 ≤ Q ^ (3/2 - (n : ℝ)) * E)
      hc₁).trans (le_of_not_ge hm)

/-- **Theorem 20.13.** The same positive constant works for all ball
centers, all admissible maps and the capacity gap in every large dimension. -/
theorem theorem_20_13 (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let δ := c * Q ^ (3/2 - (n : ℝ)) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q ^ 3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q ^ 3) := by
  obtain ⟨c,hc,h⟩ := local_lower ha h0 har hsign
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨c,hc,?_⟩
  filter_upwards [h,ht.eventually (eventually_gt_atTop (0 : ℝ)),
    ht.eventually (eventually_rpow_mul_exp_le c (3/2 - (n : ℝ)) (exponent_pos ha h0))]
    with d hl hQ hδ
  simp only [neg_zero,zero_mul,Real.exp_zero] at hδ
  exact MeanScalarTransfer.global_transfer hδ (pow_pos hQ 3) hl

end
end SedenionicHopf.Chapter20Mean
