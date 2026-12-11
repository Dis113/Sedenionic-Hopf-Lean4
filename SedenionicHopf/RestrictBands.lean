import SedenionicHopf.RestrictEnergy
import SedenionicHopf.RestrictRetention
import SedenionicHopf.RestrictTail

/-!
# Recovery of a unit band and control of the exterior

Integrating the Gaussian responses over the original spectrum compares
the thin annulus with its enlargement and bounds the exterior by one
global weighted energy. Neither estimate needs a pointwise local cap.
-/

namespace SedenionicHopf.RestrictBands

open MeasureTheory EuclideanWirtinger RestrictEnergy Chapter20Restriction Metric
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R l j L : ℝ} {Φ : Source 1 → ℂ}

/-- Frequencies for which the squared radial deficit lies in [j,j+1). -/
def thin (R l j : ℝ) : Set (Source 1) :=
  {η | j ≤ R^2 - ‖η‖^2 / l^2 ∧ R^2 - ‖η‖^2 / l^2 < j+1}

theorem measurableSet_thin (R l j : ℝ) : MeasurableSet (thin R l j) := by
  have hm : Measurable (fun η : Source 1 => R^2 - ‖η‖^2 / l^2) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- The global energy to be estimated using the integrated patch bound. -/
def weighted (l : ℝ) (Φ : Source 1 → ℂ) : ℝ :=
  ∫ η, Real.exp (π * ‖η‖^2 / l) * ‖𝓕 Φ η‖^2

theorem integrability (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (l : ℝ) :
    Integrable (𝓕 Φ) ∧ Integrable (fun η => Real.exp (π * ‖η‖^2 / l) * ‖𝓕 Φ η‖^2) := by
  have hc : Continuous (𝓕 Φ) := FourierPositive.continuous_transform hf
  have ht : HasCompactSupport (𝓕 Φ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Source 1) (2*R))
    intro η hη
    rw [mem_closedBall_zero_iff, not_le] at hη
    exact hs η hη
  refine ⟨hc.integrable_of_hasCompactSupport ht,?_⟩
  have hw : Continuous (fun η : Source 1 => Real.exp (π * ‖η‖^2 / l)) := by fun_prop
  apply (hw.mul (hc.norm.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source 1) (2*R))
  intro η hη
  rw [mem_closedBall_zero_iff, not_le] at hη
  simp [hs η hη]

/-- A unit band contributes a fixed fraction of the full Gaussian mass. -/
theorem recovery (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2) (hj : 0 ≤ j)
    (hf : Integrable Φ) (hi : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    (1/2 - 1/(4*π)) * R^2 * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      ∫ y, energy R Φ (enlarged R l j) y := by
  obtain ⟨_,hu,he⟩ := band (by linarith : 0 < R) hf hi (enlarged R l j)
  rw [he, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := thin R l j) hu
    (Filter.Eventually.of_forall fun η => mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)))
  refine setIntegral_mono_on (hi.const_mul _).integrableOn hu.integrableOn
    (measurableSet_thin R l j) ?_
  intro η hη
  exact mul_le_mul_of_nonneg_right (RestrictRetention.lower hR hl hl' hj η hη.1 hη.2)
    (sq_nonneg _)

/-- The integrated exterior estimate in terms of the weighted input spectrum. -/
theorem tail (hR : 10 ≤ R) (hl : 1 ≤ l) (hf : Integrable Φ)
    (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (L : ℝ) :
    (∫ y, energy R Φ (outside R l L) y) ≤
      Real.exp (8 * π) * R^2 * Real.exp (-π*l*(R^2+L)) * weighted l Φ := by
  obtain ⟨hi,hw⟩ := integrability hf hs l
  obtain ⟨_,hu,he⟩ := band (by linarith : 0 < R) hf
    (ParsevalL1.integrable_fourier_norm_sq hf hi) (outside R l L)
  unfold weighted
  rw [he, ← integral_const_mul]
  apply integral_mono hu (hw.const_mul _)
  intro η
  by_cases hη : ‖η‖ ≤ 2*R
  · dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (RestrictTail.upper (L := L) hR hl η hη) (sq_nonneg _)
  · simp [hs η (lt_of_not_ge hη)]

end
end SedenionicHopf.RestrictBands
