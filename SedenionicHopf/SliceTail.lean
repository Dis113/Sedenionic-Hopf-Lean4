import SedenionicHopf.Chapter20Restriction
import SedenionicHopf.GaussianWindowFourier
import Mathlib.MeasureTheory.Group.Integral

/-!
# Exterior Gaussian mass for band-limited input

On the support of the frequency cutoff the cost of moving the exponential
weight from the exterior to the center is at most half the Gaussian
exponent plus a constant. The remaining Gaussian has mass R^(-2n).
-/

namespace SedenionicHopf.SliceTail

open MeasureTheory EuclideanWirtinger GaussianWindowNorms Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l L : ℝ} {η ξ : Source n}

private theorem variation (hR : 10 ≤ R) (hη : ‖η‖ ≤ 2 * R) (ξ : Source n) :
    ‖ξ‖ ^ 2 - ‖η‖ ^ 2 ≤ R ^ 2 * ‖ξ - η‖ ^ 2 + 8 := by
  have ht : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
    linarith only [le_abs_self (‖ξ‖ - ‖η‖), abs_norm_sub_norm_le ξ η]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have h₂ := mul_le_mul_of_nonneg_left hη (norm_nonneg (ξ - η))
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hR 2) (sq_nonneg ‖ξ - η‖)
  linarith only [h₁, h₂, h₃, sq_nonneg ‖ξ - η‖, sq_nonneg (R * ‖ξ - η‖ - 4)]

private theorem exponent (hR : 10 ≤ R) (hl : 1 ≤ l) (hη : ‖η‖ ≤ 2 * R)
    (hξ : ξ ∈ outside R l L) :
    -(2 * π * R ^ 2) * ‖ξ - η‖ ^ 2 ≤
      8 * π + -π * l * (R ^ 2 + L) + π * ‖η‖ ^ 2 / l + -π * ‖ξ - η‖ ^ 2 / (R ^ 2)⁻¹ := by
  have hlp : 0 < l := by linarith
  change R ^ 2 + L < ‖ξ‖ ^ 2 / l ^ 2 at hξ
  have h :
      l * (R ^ 2 + L) - ‖η‖ ^ 2 / l ≤ R ^ 2 * ‖ξ - η‖ ^ 2 + 8 := by
    calc
      _ ≤ l * (‖ξ‖ ^ 2 / l ^ 2) - ‖η‖ ^ 2 / l :=
        sub_le_sub (mul_le_mul_of_nonneg_left hξ.le hlp.le) le_rfl
      _ = (‖ξ‖ ^ 2 - ‖η‖ ^ 2) / l := by field_simp; ring
      _ ≤ (R ^ 2 * ‖ξ - η‖ ^ 2 + 8) / l := div_le_div_of_nonneg_right (variation hR hη ξ) hlp.le
      _ ≤ _ := div_le_self (by positivity) hl
  rw [div_inv_eq_mul, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- The exterior cost is exponentially small after dividing by the
Gaussian weight at the center. No restriction on the cutoff L is needed. -/
theorem upper : ∀ {R l L : ℝ}, 10 ≤ R → 1 ≤ l →
    ∀ η : Source n, ‖η‖ ≤ 2 * R →
    (∫ ξ in outside R l L, ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖ ^ 2) ≤
      Real.exp (8 * π) * R ^ (2*n) * Real.exp (-π * l * (R ^ 2 + L)) * Real.exp (π * ‖η‖ ^ 2 / l) := by
  intro R l L hR hl η hη
  have hRp : 0 < R := by linarith
  let w := fun z : Source n => Real.exp (-π * ‖z‖ ^ 2 / (R ^ 2)⁻¹)
  let K := ((R ^ 2) ^ n) ^ 2 * (Real.exp (8 * π) * Real.exp (-π * l * (R ^ 2 + L)) *
    Real.exp (π * ‖η‖ ^ 2 / l))
  obtain ⟨hi, hm⟩ := gaussian (n := n) (by positivity : 0 < (R ^ 2)⁻¹)
  have hw : Integrable (fun ξ => K * w (ξ - η)) := (hi.comp_sub_right η).const_mul K
  have hpos : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∫ ξ in outside R l L, K * w (ξ - η) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hw.integrableOn
      filter_upwards [ae_restrict_mem (measurableSet_outside R l L)] with ξ hξ
      rw [GaussianWindowFourier.norm_sq hRp]
      unfold K w
      rw [mul_assoc (((R ^ 2) ^ n) ^ 2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent hR hl hη hξ)) (sq_nonneg _)
    _ ≤ ∫ ξ, K * w (ξ - η) :=
      setIntegral_le_integral hw (Filter.Eventually.of_forall fun _ => mul_nonneg hpos (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self w η]
      have he : (∫ ξ, w ξ) = ((R ^ 2)⁻¹)^n := hm
      rw [he, inv_pow, pow_mul]
      unfold K
      field_simp
      ring

end
end SedenionicHopf.SliceTail
