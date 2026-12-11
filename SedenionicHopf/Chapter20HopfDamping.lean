import SedenionicHopf.SphereSum
import SedenionicHopf.SphereTransfer
import SedenionicHopf.Chapter20Mean
import SedenionicHopf.Chapter20FourierTransfer

/-!
# Theorem 20.19. First moment in higher dimension

For every admissible Fourier test and n ≥ 2 the same constant controls
the mean deficit on every translated ball of radius Q³ and the capacity
gap in each sufficiently large target dimension. This gives (20.43) of
version 4.17 with polynomial factor Q^(2−n).
-/

namespace SedenionicHopf.Chapter20HopfDamping

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  UniformProjectiveChart ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity
  FourierPositive FourierTestMargin ExponentialAbsorption ShellScales WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private Chapter20Mean.mean_nonneg from SedenionicHopf.Chapter20Mean

/-- **Theorem 20.19**, including the local and global assertions.
No radiality or sharp-test hypothesis is needed. -/
theorem theorem_20_19 {n : ℕ} (hn : 2 ≤ n) {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let δ := c * Q^(2 - (n:ℝ)) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  letI : NeZero n := ⟨by omega⟩
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale hB
  obtain ⟨C,A,D,c,_,hA,hD,hc,hcenter⟩ := MeanEnvelope.centered ha h0 har hsign hκ hr
  let p := 2 + 2 * n + 6 * n + 4
  obtain ⟨b,hb,hsum⟩ := SphereSum.lower hn hB hκ hμ (exponent_eq a) hc C p
  obtain ⟨c',hc',hle,hscale⟩ := SphereTransfer.lower n hn hB hκ hμ (exponent_eq a) hb hA hD
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨c',hc',?_⟩
  filter_upwards [hcenter (2*n),ht.eventually hsum,ht.eventually hscale,
    ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_rpow_mul_exp_le c' (2 - (n:ℝ)) hB)]
    with d hz hs hsc hQ hδ
  intro Q δ
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  simp only [neg_zero, zero_mul, Real.exp_zero] at hδ
  refine MeanScalarTransfer.global_transfer hδ (pow_pos hp 3) ?_
  intro f hf
  by_cases hm : meanDeficit f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨_,G,hg,_,hmom,Φ,hi,he,hN⟩ := hz f hf hm
    exact hsc _ _ (Chapter20Mean.mean_nonneg hf) (hs hg hi he hmom) hN
  · refine le_trans ?_ (le_of_not_ge hm)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (by positivity) hle).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Instantiating the test with the Gaussian certificate gives an
unconditional bound in every dimension n ≥ 2. -/
theorem elementary {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let δ := c * Q^(2 - (n:ℝ)) * Real.exp (-Chapter20FourierTransfer.elementaryExponent n * Q)
      δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨a,har,_,ha,_,h0,hsign,he⟩ :=
    GaussianFourierCertificate.exists_elementary_certificate n
      (Nat.pos_of_ne_zero (NeZero.ne n)) (BargmannInput.dim n)
  change exponent a = Chapter20FourierTransfer.elementaryExponent n at he
  simpa only [he] using theorem_20_19 hn ha h0 har hsign

end
end SedenionicHopf.Chapter20HopfDamping
