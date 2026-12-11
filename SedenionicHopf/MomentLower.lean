import SedenionicHopf.MomentLocal
import SedenionicHopf.MomentAverage
import SedenionicHopf.MomentMinimum

/-!
# Global bounds from any planar Fourier test
-/

namespace SedenionicHopf.MomentLower

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic MetricDiscrepancy
  FourierPositive FourierTestMargin ShellScales MomentLaw
open scoped Topology ENNReal Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

open scoped FourierTransform

variable {a : SchwartzMap E ℂ} {p : ℝ≥0∞}

private theorem finite_range (hp : 1 ≤ p) (hp' : p ≤ 2)
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-exponent a * d) ≤
        MomentCost.error p d := by
  have ht : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp'
  have h₂ := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp'
  have h₁ := ENNReal.toReal_mono ht hp
  rw [ENNReal.toReal_ofNat] at h₂
  rw [ENNReal.toReal_one] at h₁
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale (exponent_pos ha h0)
  obtain ⟨c,hc,h⟩ := MomentLocal.lower h₁ h₂ ha h0 har hsign hκ hr
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with d hd hd'
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast hd'
  have hl := Real.log_pos hd1
  rw [gamma, if_pos hp']
  have hδ := MomentAverage.lower h₁ (show 0 < (d:ℝ)^3 by positivity)
    (show 0 ≤ c * ((d:ℝ) / Real.log d ^ MomentPower.loss p.toReal) *
      Real.exp (-exponent a * d) by positivity) hd'.le
    (fun f hf => hd f (fun x _ => hf x)
      (MomentAverage.integrable (zero_lt_one.trans_le h₁) hf 0 _))
  rwa [ENNReal.ofReal_toReal ht] at hδ

/-- The bound does not need radiality, including at and above the quadratic endpoint. -/
theorem lower (hp : 1 ≤ p) (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-exponent a * d) ≤
        MomentCost.error p d := by
  rcases le_total p 2 with h | h
  · exact finite_range hp h ha h0 har hsign
  obtain ⟨c,hc,hl⟩ := finite_range (by norm_num : (1:ℝ≥0∞) ≤ 2) le_rfl ha h0 har hsign
  refine ⟨c,hc,?_⟩
  filter_upwards [hl] with d hd
  rw [gamma_zero h]
  rw [gamma_zero le_rfl] at hd
  exact hd.trans (MomentCost.compare h d)

/-- A fully unconditional fallback, valid for every moment including the supremum. -/
theorem elementary (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-2 * d) ≤ MomentCost.error p d := by
  obtain ⟨a,har,_,ha,_,h0,hsign,he⟩ :=
    GaussianFourierCertificate.exists_elementary_certificate 1 (by decide) (BargmannInput.dim 1)
  change exponent a = Chapter20FourierTransfer.elementaryExponent 1 at he
  norm_num [Chapter20FourierTransfer.elementaryExponent, Real.rpow_two] at he
  simpa only [he] using lower hp ha h0 har hsign

/-- Positivity in every finite dimension follows already from the Gaussian certificate. -/
theorem positive (hp : 1 ≤ p) (d : ℕ) : 0 < MomentCost.error p d := by
  obtain ⟨c,hc,h⟩ := elementary hp
  obtain ⟨D,hD,hd,hd'⟩ := (h.and ((eventually_ge_atTop d).and (eventually_gt_atTop 1))).exists
  have hd1 : 1 < (D:ℝ) := by exact_mod_cast hd'
  have hl := Real.log_pos hd1
  exact lt_of_lt_of_le (by positivity) (hD.trans (MomentCost.antitone p hd))

end
end SedenionicHopf.MomentLower
