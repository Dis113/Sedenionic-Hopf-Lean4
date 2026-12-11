import SedenionicHopf.GaussianWindowFourier
import Mathlib.MeasureTheory.Group.Integral
import SedenionicHopf.GaussianCapture

/-!
# Gaussian mass retained in an enlarged annulus

Every center in the thin band has an entire ball of radius 1/R
in the enlargement. The minimum Gaussian density on that ball
gives a positive coefficient in every source dimension.
-/

namespace SedenionicHopf.SliceRetention

open MeasureTheory Metric EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

private theorem variation {R l : ℝ} (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    {ξ η : Source n} (hη : ‖η‖ ^ 2 / l ^ 2 ≤ R ^ 2) (hd : R * ‖ξ - η‖ ≤ 1) :
    |‖ξ‖ ^ 2 / l ^ 2 - ‖η‖ ^ 2 / l ^ 2| ≤ 5 := by
  have hlp : 0 < l := by linarith
  have hRp : 0 < R := by linarith
  have he : ‖η‖ ≤ 2 * R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_comm, mul_pow]
    exact ((div_le_iff₀ (pow_pos hlp 2)).mp hη).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlp.le hl' 2) (sq_nonneg R))
  have hd' := (abs_norm_sub_norm_le ξ η).trans
    ((le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ R by linarith)).trans hd)
  have hs : ‖ξ‖ + ‖η‖ ≤ 5 * R := by
    linarith only [hR, he, (abs_le.mp hd').2]
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hlp 2), sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (div_le_self (by positivity) (one_le_pow₀ hl)).trans ?_
  have hh := mul_le_mul (abs_norm_sub_norm_le ξ η) hs
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  linarith only [hh, hd]

private theorem retained {R : ℝ} (hr : 0 < R) {s : Set (Source n)}
    (η : Source n) (hball : ∀ ξ, R * ‖ξ - η‖ ≤ 1 → ξ ∈ s) :
    GaussianCapture.mass n * R ^ (2*n) ≤
      ∫ ξ in s, ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖ ^ 2 := by
  have hmem {ξ : Source n} (hξ : ξ ∈ ball η R⁻¹) : R * ‖ξ-η‖ ≤ 1 := by
    rw [mem_ball, dist_eq_norm, ← one_div, lt_div_iff₀ hr, mul_comm] at hξ
    exact hξ.le
  have hi := (GaussianWindowFourier.mass n hr).1.comp_sub_right η
  refine le_trans ?_ (setIntegral_mono_set (s := ball η R⁻¹) hi.integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (fun ξ hξ => hball ξ (hmem hξ))))
  have hv : volume.real (ball η R⁻¹) =
      (R ^ (2*n))⁻¹ * volume.real (ball (0 : Source n) 1) := by
    rw [← inv_pow, ← mul_one R⁻¹, measureReal_def,
      Measure.addHaar_ball_mul_of_pos volume η (inv_pos.mpr hr), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), BargmannInput.dim, measureReal_def, mul_one]
  calc
    _ = (((R^2)^n)^2 * Real.exp (-(2*π))) * volume.real (ball η R⁻¹) := by
      rw [hv, GaussianCapture.mass, pow_mul]
      field_simp
      ring
    _ ≤ _ := by
      refine setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne ?_ hi.integrableOn
      intro ξ hξ
      rw [GaussianWindowFourier.norm_sq hr]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have h := pow_le_one₀ (by positivity : 0 ≤ R * ‖ξ - η‖) (hmem hξ) (n := 2)
      linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- A fixed positive fraction of the window mass lies in the enlarged
annulus, uniformly over centers in the thin shell. -/
theorem lower : ∀ {R l j : ℝ}, 10 ≤ R → 1 ≤ l → l ≤ 2 → 0 ≤ j →
    ∀ η : Source n, j ≤ R ^ 2 - ‖η‖ ^ 2 / l ^ 2 → R ^ 2 - ‖η‖ ^ 2 / l ^ 2 < j + 1 →
      GaussianCapture.mass n * R ^ (2*n) ≤ ∫ ξ in {ξ : Source n | j - 10 ≤ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ∧
        R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ j + 11},
        ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖ ^ 2 := by
  intro R l j hR hl hl' hj η h₁ h₂
  refine retained (by linarith : 0 < R) η ?_
  intro ξ hξ
  obtain ⟨ha, hb⟩ := abs_le.mp (variation hR hl hl' (by linarith only [h₁, hj]) hξ)
  change j - 10 ≤ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ∧ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ j + 11
  exact ⟨by linarith only [h₁, hb], by linarith only [h₂, ha]⟩

end
end SedenionicHopf.SliceRetention
