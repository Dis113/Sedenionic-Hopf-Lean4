import SedenionicHopf.Chapter20SphereAnnulus
import SedenionicHopf.SphereSumScalar
import SedenionicHopf.MeanPairLower

/-!
# The first moment after summation over the spherical bands

Apply the estimate for a single band to the same centered spectrum
at every index in the lower bound of SliceNeed.need33. The weight
(j + 1) exp(−π j/6) has a finite sum independent of the radius.
-/

namespace SedenionicHopf.SphereSum

open MeasureTheory Filter EuclideanWirtinger WindowDecay BargmannInput
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private MeanPairLower.scales from SedenionicHopf.MeanPairLower

/-- The shell mass gives a lower bound for the normalized physical
first moment. The only dimensional loss is R raised to 2n−2. -/
theorem lower {n : ℕ} (hn : 2 ≤ n) {B κ μ c : ℝ} (hB : 0 < B)
    (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2)
    (hc : 0 < c) (C : ℝ) (p : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ},
      let S := width κ Q
      let V := (S^2/2)^n
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      c * V ≤ MeanShell.mass (Q^2) S R G →
      b * R^2 * Real.exp (-(π*l*R^2/2)) ≤ R^(2*n-2) * ((∫ x, ‖Φ x‖)/V) := by
  obtain ⟨K,hK,hbands⟩ := Chapter20SphereAnnulus.bands hn hB hκ hμ C p
  obtain ⟨b,hb,hlow⟩ := SphereSumScalar.lower (by positivity : 0 < c/4) hK.le
  refine ⟨b,hb,?_⟩
  filter_upwards [MeanPairLower.scales hκ hμ hBμ, SliceNeed.need33 n hκ hc, hbands]
    with Q hsc hneed ht
  intro d G Φ S V R l hg hf he hm
  have hS : 0 < S := hsc.1
  have hR : 1 ≤ R := hsc.2.1
  have hv : 0 < V := by unfold V; positivity
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  refine hlow _ _ hR hl (integral_nonneg fun x => norm_nonneg (Φ x)) hv
    (pow_nonneg (zero_le_one.trans hR) _) (hneed hR hsc.2.2.1 hf he hm) ?_ ?_
  · exact fun i _ hj => ht i hj hg hf he
  · intro i hi
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))

end
end SedenionicHopf.SphereSum
