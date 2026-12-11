import SedenionicHopf.DampSumScalar
import SedenionicHopf.DampSumScale

/-!
# Transfer from the annular estimates to planar mean deficit

The annular lower bound is applied to exactly the centered witness
used in the physical L¹ estimate. All constants in the sum are uniform
over the contributing bands.
-/

namespace SedenionicHopf.Chapter20DampTransfer

open MeasureTheory Metric Filter EuclideanWirtinger UniformProjectiveChart
  ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput DampSum
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower
open private Chapter20Mean.mean_nonneg from SedenionicHopf.Chapter20Mean

/-- Uniform lower estimate for the localized mass. -/
theorem summed {B κ μ C c : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hc : 0 < c) (hband : Bands B κ μ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ}
      {G : Source 1 → Source d} {Φ : Source 1 → ℂ},
      let S := width κ Q
      let V := S^2 / 2
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^14 * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      c * V ≤ MeanShell.mass (Q^2) S R G →
      b * (R^2 / Real.log (2*R)^((3:ℝ)/2)) * Real.exp (-(π*l*R^2/2)) ≤ (∫ x, ‖Φ x‖)/V := by
  obtain ⟨K,hK,h⟩ := hband
  obtain ⟨b,hb,hb'⟩ := DampSumScalar.lower (by positivity : 0 < c/4) hK
  refine ⟨b,hb,?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, Chapter20Need.need33 hκ hc, h]
    with Q hsc hn ht
  intro d G Φ S V R l hg hf he hm
  have hv : 0 < V := div_pos (pow_pos hsc.1 _) (by norm_num)
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  refine hb' _ _ hsc.2.1 hl (integral_nonneg fun x => norm_nonneg (Φ x)) hv
    (hn hsc.2.1 hsc.2.2.1 hf he hm) ?_
  intro i hi
  have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ht hg hf he i ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)))

variable {a : SchwartzMap (Source 1) ℂ} {κ : ℝ}

/-- The annular test at every contributing index implies the local and
global lower bounds with the logarithmic loss in Theorem 20.17. -/
theorem of_bands (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (hband : ∀ C : ℝ, 0 < C → Bands (exponent a) κ (squaredLength a) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨C,A,D,c,hC,hA,_,hc,hcenter⟩ := MeanEnvelope.centered ha h0 har hsign hκ hr
  obtain ⟨b,hb,hsum⟩ := summed hκ hμ (exponent_eq a) hc (hband C hC)
  obtain ⟨c',hc',hle,hscale⟩ := DampSumScale.lower hκ hμ (exponent_eq a) hb hA D
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := hcenter 2
  simp only [dimensionScale, Nat.cast_one, div_one, Real.rpow_one, pow_one] at hh
  refine ⟨c', hc', ?_⟩
  filter_upwards [hh, ht.eventually hsum, ht.eventually hscale,
    ht.eventually (eventually_ge_atTop (1 : ℝ)), ht.eventually (eventually_ge_atTop (Real.exp 1)),
    ht.eventually (eventually_pow_mul_exp_le 1 2 hB)] with d hz hs hsc hQ he hδ
  intro Q δ
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hl := (DampSumScale.log_bounds hQ he).1
  have hle' : δ ≤ Q^2 * Real.exp (-exponent a * Q) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (div_nonneg hp.le (zero_le_one.trans hl)) hle).trans
      ((div_le_self hp.le hl).trans ?_)
    exact le_self_pow₀ hQ (by decide)
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hδ
  refine MeanScalarTransfer.global_transfer (hle'.trans hδ) (pow_pos hp 3) ?_
  intro f hf
  by_cases hm : meanDeficit f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨z,G,hg,_,hmom,Φ,hi,he',hN⟩ := hz f hf hm
    exact hsc _ _ (Chapter20Mean.mean_nonneg hf) (hs hg hi he' hmom) hN
  · exact hle'.trans (le_of_not_ge hm)

end
end SedenionicHopf.Chapter20DampTransfer
