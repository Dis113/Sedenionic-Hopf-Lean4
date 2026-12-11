import SedenionicHopf.Chapter20RestrictionTransfer

/-!
# Uniform band estimate for the centered planar test in Theorem 20.17
-/

namespace SedenionicHopf.DampSum

open Filter MeasureTheory EuclideanWirtinger WindowDecay BargmannInput
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The one-third power bound on every thin band of the same witness.
All constants are chosen before the dimension or band index. -/
def Bands (B κ μ C : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      let V := S^2/2
      Good (Q^2) (C * Q^14 * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∀ i : ℕ, (i:ℝ) ≤ R^2/2 →
        Chapter20Need.part R l V Φ i ≤ K * Real.sqrt (Real.log (2*R)) *
          ((Real.exp (π*l*(R^2-i)/2) / R^2 * (∫ x, ‖Φ x‖) / V) ^ (1/3:ℝ))

end
end SedenionicHopf.DampSum
