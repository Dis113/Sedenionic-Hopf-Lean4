import SedenionicHopf.SliceBands
import SedenionicHopf.SliceRetention
import SedenionicHopf.SliceTail

/-!
# Recovery of a unit band and control of the exterior

Integrating the Gaussian responses over the original spectrum compares
the thin annulus with its enlargement and bounds the exterior by one
global weighted energy. Neither estimate needs a pointwise local cap.
-/

namespace SedenionicHopf.SliceEnergy

open SliceBands MeasureTheory EuclideanWirtinger RestrictEnergy Chapter20Restriction Metric
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L : ℝ} {Φ : Source n → ℂ}

/-- A unit band contributes a fixed fraction of the full Gaussian mass. -/
theorem recovery (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2) (hj : 0 ≤ j)
    (hf : Integrable Φ) (hi : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    GaussianCapture.mass n * R^(2*n) * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      ∫ y, energy R Φ (enlarged R l j) y := by
  obtain ⟨_,hu,he⟩ := band (by linarith : 0 < R) hf hi (enlarged R l j)
  rw [he, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := thin R l j) hu
    (Filter.Eventually.of_forall fun η => mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)))
  refine setIntegral_mono_on (hi.const_mul _).integrableOn hu.integrableOn
    (measurableSet_thin R l j) ?_
  intro η hη
  exact mul_le_mul_of_nonneg_right (SliceRetention.lower hR hl hl' hj η hη.1 hη.2)
    (sq_nonneg _)

/-- The integrated exterior estimate in terms of the weighted input spectrum. -/
theorem tail (hR : 10 ≤ R) (hl : 1 ≤ l) (hf : Integrable Φ)
    (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (L : ℝ) :
    (∫ y, energy R Φ (outside R l L) y) ≤
      Real.exp (8 * π) * R^(2*n) * Real.exp (-π*l*(R^2+L)) * weighted l Φ := by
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
    exact mul_le_mul_of_nonneg_right (SliceTail.upper (L := L) hR hl η hη) (sq_nonneg _)
  · simp [hs η (lt_of_not_ge hη)]

end
end SedenionicHopf.SliceEnergy
