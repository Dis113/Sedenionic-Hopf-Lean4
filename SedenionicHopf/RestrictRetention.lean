import SedenionicHopf.GaussianWindowFourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Real.Pi.Bounds

/-!
# Mass retained by an enlarged planar annulus

The enlarged annulus contains the radius 1/R ball about every point in
the unit shell. The exact second moment of the spectral window controls
the discarded Gaussian mass uniformly in the shell index.
-/

namespace SedenionicHopf.RestrictRetention

open MeasureTheory EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem variation {R l : ℝ} (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    {ξ η : Source 1} (hη : ‖η‖ ^ 2 / l ^ 2 ≤ R ^ 2) (hd : R * ‖ξ - η‖ ≤ 1) :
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

private theorem retained {R : ℝ} (hR : 0 < R) {s : Set (Source 1)}
    (hs : MeasurableSet s) (η : Source 1) (hball : ∀ ξ, R * ‖ξ - η‖ ≤ 1 → ξ ∈ s) :
    (1 / 2 - 1 / (4 * π)) * R ^ 2 ≤
      ∫ ξ in s, ‖𝓕 (fun x : Source 1 => (W R x : ℂ)) (ξ - η)‖ ^ 2 := by
  let f := fun ξ : Source 1 => ‖𝓕 (fun x : Source 1 => (W R x : ℂ)) ξ‖ ^ 2
  let g := fun ξ : Source 1 => ‖ξ‖ ^ 2 * f ξ
  let u := fun ξ : Source 1 => f (ξ - η)
  let v := fun ξ : Source 1 => g (ξ - η)
  obtain ⟨hi, hm⟩ := GaussianWindowFourier.mass 1 hR
  obtain ⟨hi', hm'⟩ := GaussianWindowFourier.second_moment 1 hR
  have hu : Integrable u := hi.comp_sub_right η
  have hv : Integrable v := hi'.comp_sub_right η
  have hbound (ξ : Source 1) : u ξ ≤ s.indicator u ξ + R ^ 2 * v ξ := by
    have hpos : 0 ≤ u ξ := sq_nonneg _
    have he : R ^ 2 * v ξ = (R * ‖ξ - η‖) ^ 2 * u ξ := by
      unfold v g u
      rw [mul_pow, mul_assoc]
    rw [he]
    by_cases hξ : ξ ∈ s
    · rw [Set.indicator_of_mem hξ]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hpos)
    · rw [Set.indicator_of_not_mem hξ, zero_add]
      have hd : 1 < R * ‖ξ - η‖ := lt_of_not_ge (mt (hball ξ) hξ)
      exact le_mul_of_one_le_left hpos (one_le_pow₀ hd.le)
  have hb := integral_mono hu ((hu.indicator hs).add (hv.const_mul (R ^ 2))) hbound
  simp only [Pi.add_apply] at hb
  rw [integral_add (hu.indicator hs) (hv.const_mul (R ^ 2)), integral_const_mul,
    integral_indicator hs] at hb
  have hmu : (∫ ξ, u ξ) = R ^ 2 / 2 := by
    rw [integral_sub_right_eq_self f η]
    exact hm.trans (pow_one _)
  have hmv : R ^ 2 * (∫ ξ, v ξ) = R ^ 2 / (4 * π) := by
    rw [integral_sub_right_eq_self g η]
    change R ^ 2 * (∫ ξ : Source 1, ‖ξ‖ ^ 2 * ‖𝓕 (fun x : Source 1 => (W R x : ℂ)) ξ‖ ^ 2) = _
    rw [hm', pow_one, Nat.cast_one]
    field_simp
    ring
  rw [hmu, hmv] at hb
  change _ ≤ ∫ ξ in s, u ξ
  rw [show (1 / 2 - 1 / (4 * π)) * R ^ 2 = R ^ 2 / 2 - R ^ 2 / (4 * π) by ring]
  exact sub_le_iff_le_add.mpr hb

theorem coefficient_pos : 0 < 1 / 2 - 1 / (4 * π) := by
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 4 * π)]
  linarith [Real.pi_gt_three]

/-- A fixed positive fraction of the window mass lies in the enlarged
annulus, uniformly over centers in the thin shell. -/
theorem lower : ∀ {R l j : ℝ}, 10 ≤ R → 1 ≤ l → l ≤ 2 → 0 ≤ j →
    ∀ η : Source 1, j ≤ R ^ 2 - ‖η‖ ^ 2 / l ^ 2 → R ^ 2 - ‖η‖ ^ 2 / l ^ 2 < j + 1 →
      (1 / 2 - 1 / (4 * π)) * R ^ 2 ≤ ∫ ξ in {ξ : Source 1 | j - 10 ≤ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ∧
        R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ j + 11},
        ‖𝓕 (fun x : Source 1 => (W R x : ℂ)) (ξ - η)‖ ^ 2 := by
  intro R l j hR hl hl' hj η h₁ h₂
  have h : Measurable (fun ξ : Source 1 => R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2) := by fun_prop
  refine retained (by linarith : 0 < R)
    ((measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)) η ?_
  intro ξ hξ
  obtain ⟨ha, hb⟩ := abs_le.mp (variation hR hl hl' (by linarith only [h₁, hj]) hξ)
  change j - 10 ≤ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ∧ R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ j + 11
  exact ⟨by linarith only [h₁, hb], by linarith only [h₂, ha]⟩

end
end SedenionicHopf.RestrictRetention
