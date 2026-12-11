import SedenionicHopf.RestrictEnergy
import SedenionicHopf.Chapter20Restriction

/-!
# Shell bands and weighted spectral energy in complex dimension n
-/

namespace SedenionicHopf.SliceBands

open MeasureTheory EuclideanWirtinger RestrictEnergy Chapter20Restriction Metric
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L : ℝ} {Φ : Source n → ℂ}

/-- Frequencies for which the squared radial deficit lies in [j,j+1). -/
def thin (R l j : ℝ) : Set (Source n) :=
  {η | j ≤ R^2 - ‖η‖^2 / l^2 ∧ R^2 - ‖η‖^2 / l^2 < j+1}

theorem measurableSet_thin (R l j : ℝ) : MeasurableSet (thin R l j : Set (Source n)) := by
  have hm : Measurable (fun η : Source n => R^2 - ‖η‖^2 / l^2) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- The global energy to be estimated using the integrated patch bound. -/
def weighted (l : ℝ) (Φ : Source n → ℂ) : ℝ :=
  ∫ η, Real.exp (π * ‖η‖^2 / l) * ‖𝓕 Φ η‖^2

theorem integrability (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (l : ℝ) :
    Integrable (𝓕 Φ) ∧ Integrable (fun η => Real.exp (π * ‖η‖^2 / l) * ‖𝓕 Φ η‖^2) := by
  have hc : Continuous (𝓕 Φ) := FourierPositive.continuous_transform hf
  have ht : HasCompactSupport (𝓕 Φ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) (2*R))
    intro η hη
    rw [mem_closedBall_zero_iff, not_le] at hη
    exact hs η hη
  refine ⟨hc.integrable_of_hasCompactSupport ht,?_⟩
  have hw : Continuous (fun η : Source n => Real.exp (π * ‖η‖^2 / l)) := by fun_prop
  apply (hw.mul (hc.norm.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) (2*R))
  intro η hη
  rw [mem_closedBall_zero_iff, not_le] at hη
  simp [hs η hη]

end
end SedenionicHopf.SliceBands
