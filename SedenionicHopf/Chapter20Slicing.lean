import SedenionicHopf.SliceSum
import SedenionicHopf.SliceScale
import SedenionicHopf.Chapter20SliceCaps
import SedenionicHopf.Chapter20Mean
import SedenionicHopf.Chapter20FourierTransfer

/-!
# Corollary 20.15. Slicing in higher dimensions

The gain over the first-moment estimate is Q^(1/4) in each positive
source dimension. One constant works for all maps and centers, as
well as the capacity gap.
-/

namespace SedenionicHopf.Chapter20Slicing

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  UniformProjectiveChart ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity
  FourierPositive FourierTestMargin ExponentialAbsorption ShellScales WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem large_radius {μ : ℝ} (hμ : 0 < μ) (L : ℝ) :
    ∀ᶠ Q : ℝ in atTop, let R := Real.sqrt (μ*Q+1)
      20 ≤ R ∧ L ≤ R^2/8 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (400 / μ),
    eventually_ge_atTop (8*L / μ)] with Q hq h₁ h₂
  intro R
  have hr : R^2 = μ*Q+1 := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ hμ] at h₁ h₂
  exact ⟨le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _), by linarith⟩

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower
open private Chapter20Mean.mean_nonneg from SedenionicHopf.Chapter20Mean

set_option maxHeartbeats 800000 in
/-- **Corollary 20.15.** The estimate holds for all admissible real
Fourier tests, including nonradial tests, in every complex dimension n ≥ 1. -/
theorem corollary_20_15 {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let δ := c * Q^(7/4 - (n:ℝ)) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale hB
  obtain ⟨C,A,D,c,_,hA,hD,hc,hcenter⟩ := MeanEnvelope.centered ha h0 har hsign hκ hr
  let p := 2 + 2 * n + 6 * n + 4
  obtain ⟨K,hK,hu⟩ := Chapter20SliceCaps.localCap n hB hκ hμ C p
  obtain ⟨H,hH,hv⟩ := Chapter20SliceCaps.globalMass n hB hκ hμ C p
  obtain ⟨L,b,_,hb,hsum⟩ := SliceSum.summed n hκ hc hK hH
  obtain ⟨c',hc',hle,hscale⟩ := SliceScale.lower n hκ hμ (exponent_eq a) hb hA hD
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨c',hc',?_⟩
  filter_upwards [hcenter (2*n), ht.eventually hu, ht.eventually hv,
    ht.eventually hsum, ht.eventually hscale, ht.eventually (large_radius hμ L),
    ht.eventually (MeanPairLower.scales hκ hμ (exponent_eq a)),
    ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_rpow_mul_exp_le c' (7/4 - (n:ℝ)) hB)]
    with d hz hu' hv' hs hsc hR hl hQ hδ
  intro Q δ
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  simp only [neg_zero, zero_mul, Real.exp_zero] at hδ
  refine MeanScalarTransfer.global_transfer hδ (pow_pos hp 3) ?_
  intro f hf
  by_cases hm : meanDeficit f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨_,G,hg,_,hmom,Φ,hi,he,hN⟩ := hz f hf hm
    have hlo := hs hR.1 hR.2 hl.2.2.1 hi he hmom (hu' hg hi he) (hv' hg hi he)
    exact hsc _ _ (Chapter20Mean.mean_nonneg hf) hlo hN
  · refine le_trans ?_ (le_of_not_ge hm)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (by positivity) hle).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Instantiating the test with the Gaussian certificate gives an
unconditional bound in each positive dimension. -/
theorem elementary (n : ℕ) [NeZero n] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let δ := c * Q^(7/4 - (n:ℝ)) * Real.exp (-Chapter20FourierTransfer.elementaryExponent n * Q)
      δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  obtain ⟨a,har,_,ha,_,h0,hsign,he⟩ :=
    GaussianFourierCertificate.exists_elementary_certificate n
      (Nat.pos_of_ne_zero (NeZero.ne n)) (BargmannInput.dim n)
  change exponent a = Chapter20FourierTransfer.elementaryExponent n at he
  simpa only [he] using corollary_20_15 ha h0 har hsign

end
end SedenionicHopf.Chapter20Slicing
