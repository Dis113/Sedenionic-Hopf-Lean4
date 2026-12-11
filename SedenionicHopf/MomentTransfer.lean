import SedenionicHopf.MomentUniform
import SedenionicHopf.MomentSumScalar
import SedenionicHopf.MomentSumScale

/-!
# Transfer from the annular estimates to the normalized moments

The annular lower bound is applied to exactly the centered witness
used in the physical Lᵖ estimate. All constants in the sum are uniform
over the contributing bands.
-/

namespace SedenionicHopf.MomentTransfer

open MeasureTheory Metric Filter EuclideanWirtinger UniformProjectiveChart
  ProjectiveMetric Chapter20MeanDeficit ProjectiveCapacity FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput MomentPower
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- Uniform lower estimate for the localized mass. -/
theorem summed {B κ μ c p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hB : 0 < B)
    (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hc : 0 < c) (C : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ}
      {G : Source 1 → Source d} {Φ : Source 1 → ℂ},
      let S := width κ Q
      let V := S^2 / 2
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^14 * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      MemLp Φ (ENNReal.ofReal p) volume → c * V ≤ MeanShell.mass (Q^2) S R G →
      b * (R^2 / Real.log (2*R)^(loss p)) * Real.exp (-(π*l*R^2/2)) ≤
        (eLpNorm Φ (ENNReal.ofReal p) volume).toReal / V^(1/p) := by
  obtain ⟨K,hK,h⟩ := MomentUniform.bands hB hκ hμ C hp hp'
  obtain ⟨hloss,_,ha⟩ := bounds hp hp'
  obtain ⟨b,hb,hb'⟩ := MomentSumScalar.lower (by positivity : 0 < c/4) hK.le hloss ha
  refine ⟨b,hb,?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, Chapter20Need.need33 hκ hc, h]
    with Q hsc hn ht
  intro d G Φ S V R l hg hf he hmem hm
  have hv : 0 < V := div_pos (pow_pos hsc.1 _) (by norm_num)
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  refine hb' _ _ hsc.2.1 hl (by positivity)
    (hn hsc.2.1 hsc.2.2.1 hf he hm) ?_
  intro i hi
  have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ht hg hf he hmem i ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)))

end
end SedenionicHopf.MomentTransfer
