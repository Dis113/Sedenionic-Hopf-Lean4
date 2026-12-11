import SedenionicHopf.SliceCover
import SedenionicHopf.SliceOffset
import SedenionicHopf.PatchCover

/-!
# Fourier restriction on a thick annulus in real dimension 2n

A finite family of complex lines sees every direction. Comparing the
area of a section with the volume of the ball of offsets recovers the
factor R^(2n-2) multiplying the planar L¹ contribution. The exterior
coefficient is independent of R.
-/

namespace SedenionicHopf.Chapter20SliceRestriction

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  SliceFrames Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L : ℝ}

private theorem radial (hR : 20 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) {ξ : Source n} (hξ : ξ ∈ enlarged R l j) : ‖ξ‖ ≤ 3*R := by
  have hr : 0 < R := by linarith
  have hp := zero_lt_one.trans_le hl
  have h : ‖ξ‖^2/l^2 ≤ R^2+10 := by linarith only [hξ.1,hj]
  have he := ((div_le_iff₀ (pow_pos hp 2)).mp h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl' 2) (by positivity))
  have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hR 2
  exact le_of_sq_le_sq (by linarith only [he,h₀]) (by positivity)

private theorem balance {A V c C m I D N E : ℝ}
    (hr : 0 < R) (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hV : 0 ≤ V) (hA : A ≤ V * R^(2*n)) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : c * R^2 * I ≤ m * (A * (1280000 * D / R * N^2) + 32 * (C * R^2 * E))) :
    let F := m * (1280000 * V + C) / c
    I ≤ F * (R^(2*n)/R^3) * D * N^2 + 32 * (F * E) := by
  intro F
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c * R^2)
  refine h.trans ?_
  calc
    _ ≤ m * (V * R^(2*n) * (1280000 * D / R * N^2) +
        32 * ((1280000 * V + C) * R^2 * E)) := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ m * ((1280000 * V + C) * (R^(2*n) * D / R * N^2) +
        32 * ((1280000 * V + C) * R^2 * E)) := by
      apply mul_le_mul_of_nonneg_left _ hm
      refine add_le_add ?_ le_rfl
      rw [show V * R^(2*n) * (1280000 * D / R * N^2) =
        1280000 * V * (R^(2*n) * D / R * N^2) by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)
    _ = _ := by unfold F; field_simp; ring

/-- The sliced estimate in Corollary 20.15. The same constant works at
all radii and for all integrable signals with finite spectral energy. -/
def Estimate (n : ℕ) (F : ℝ) : Prop :=
  ∀ {R l j L : ℝ}, 20 ≤ R → 1 ≤ l → l ≤ 2 → 0 ≤ j → j ≤ R^2/2 → 20 ≤ L → L ≤ R^2/8 →
    ∀ {w : Source n → ℂ}, Integrable w → Integrable (fun ξ => ‖𝓕 w ξ‖^2) →
    (∫ ξ in enlarged R l j, ‖𝓕 w ξ‖^2) ≤
      F * (R^(2*n)/R^3) * Real.sqrt (1+j+L) * (∫ x, ‖w x‖)^2 +
      32 * (F * ∫ ξ in outside R l L, ‖𝓕 w ξ‖^2)

/-- The exterior term carries no power of the radius. -/
theorem restriction (n : ℕ) [NeZero n] : ∃ F : ℝ, 0 ≤ F ∧ Estimate n F := by
  obtain ⟨s,hs⟩ := SliceFrames.cover n
  obtain ⟨V,hV,hv⟩ := PatchCover.volume_ball n (1/4)
  have hc := SliceVolume.c_pos
  have hC := SliceVolume.C_pos
  refine ⟨(s.card : ℝ) * (1280000 * V + SliceVolume.C) / SliceVolume.c,by positivity,?_⟩
  intro R l j L hR hl hl' hj hj' hL hL' w hw hi
  have hr : 0 < R := by linarith
  have hb := hv hr 0
  rw [show 1/4 * R = R/4 by ring] at hb
  rw [← integral_indicator (measurableSet_enlarged R l j)]
  refine balance hr hc hC.le (Nat.cast_nonneg s.card) hV hb (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) ?_
  refine SliceCover.bound s hs hr (hi.indicator (measurableSet_enlarged R l j))
    (fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) ?_
    (fun a _ => SliceOffset.bound a hR hl hl' hj hj' hL hL' hw hi)
  intro ξ hξ
  exact Set.indicator_of_not_mem (mt (radial hR hl hl' hj) (not_le.mpr hξ)) _

end
end SedenionicHopf.Chapter20SliceRestriction
