import SedenionicHopf.Chapter20Need
import SedenionicHopf.RestrictScale
import SedenionicHopf.Chapter20Mean

/-!
# Reduction of Theorem 20.14 to two estimates on the Bargmann lift

The local cap and the global weighted energy are explicit hypotheses.
The argument fixes their constants before the shell offset or the target
dimension is chosen. It uses the same L¹ witness in both estimates.
-/

namespace SedenionicHopf.Chapter20RestrictionTransfer

open MeasureTheory Metric Filter EuclideanWirtinger UniformProjectiveChart
  ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput RestrictEnergy
  RestrictBands Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The uniform localized spectral cap in equation `caplocal33`. -/
def LocalCap (B κ μ C : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^14 * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∀ i : ℕ, (i : ℝ) ≤ R^2/2 → ∀ y,
        energy R Φ (enlarged R l i) y ≤ K * R^6 * Real.exp (-π*l*(R^2-i))

/-- The weighted input bound needed for the exterior estimate. The global
patch estimate in the manuscript is one way to prove this hypothesis. -/
def GlobalMass (B κ μ C : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^14 * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      weighted l Φ ≤ H * (S^2/2) * R^4

private theorem large_radius {μ : ℝ} (hμ : 0 < μ) (L : ℝ) :
    ∀ᶠ Q : ℝ in atTop, let R := Real.sqrt (μ*Q+1)
      10 ≤ R ∧ L ≤ R^2/4 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (100 / μ),
    eventually_ge_atTop (4*L / μ)] with Q hq h₁ h₂
  intro R
  have hr : R^2 = μ*Q+1 := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ hμ] at h₁ h₂
  exact ⟨le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _), by linarith⟩

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower
open private Chapter20Mean.mean_nonneg from SedenionicHopf.Chapter20Mean

variable {a : SchwartzMap (Source 1) ℂ} {κ : ℝ}

set_option maxHeartbeats 800000 in
/-- Conditional planar transfer. Both the capacity gap and the local
mean on every disk have the same lower bound once the two uniform
estimates on the localized lift have been supplied. -/
theorem of_cap_and_mass (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (hcap : ∀ C : ℝ, 0 < C → LocalCap (exponent a) κ (squaredLength a) C)
    (hmass : ∀ C : ℝ, 0 < C → GlobalMass (exponent a) κ (squaredLength a) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * Q^((3:ℝ)/4) * Real.exp (-exponent a * Q)
      δ ≤ 1 - capacity 1 d ∧
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasContractiveMetricAt f y) →
        δ ≤ meanDeficitAt f z (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨C,A,D,c,hC,hA,hD,hc,hcenter⟩ := MeanEnvelope.centered ha h0 har hsign hκ hr
  obtain ⟨K,hK,hu⟩ := hcap C hC
  obtain ⟨H,hH,hv⟩ := hmass C hC
  obtain ⟨L,b,_,hb,hsum⟩ := Chapter20Need.summed hκ hc hK hH
  obtain ⟨c',hc',hle,hscale⟩ := RestrictScale.lower hκ hμ (exponent_eq a) hb hA hD
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := hcenter 2
  simp only [dimensionScale, Nat.cast_one, div_one, Real.rpow_one, pow_one] at hh
  refine ⟨c', hc', ?_⟩
  filter_upwards [hh, ht.eventually hu, ht.eventually hv, ht.eventually hsum, ht.eventually hscale,
    ht.eventually (large_radius hμ L), ht.eventually (MeanPairLower.scales hκ hμ (exponent_eq a)),
    ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_rpow_mul_exp_le c' (3/4) hB)]
    with d hz hu' hv' hs hsc hR hl hQ hδ
  intro Q δ
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  simp only [neg_zero, zero_mul, Real.exp_zero] at hδ
  refine MeanScalarTransfer.global_transfer hδ (pow_pos hp 3) ?_
  intro f hf
  by_cases hm : meanDeficit f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨z,G,hg,_,hmom,Φ,hi,he,hN⟩ := hz f hf hm
    have h₁ := hu' hg hi he
    have h₂ := hv' hg hi he
    have h₃ := hs hR.1 hR.2 hl.2.2.1 hi he hmom h₁ h₂
    exact hsc _ _ (Chapter20Mean.mean_nonneg hf) h₃ hN
  · refine le_trans ?_ (le_of_not_ge hm)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (by positivity) hle).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)

end
end SedenionicHopf.Chapter20RestrictionTransfer
