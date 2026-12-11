import SedenionicHopf.SliceFrames
import SedenionicHopf.SliceRadius
import SedenionicHopf.Chapter20Restriction
import SedenionicHopf.BargmannInput

/-!
# Planar Fourier restriction along an affine plane

The representation of a Fourier transform restricts to the plane.
Translating its second vector absorbs the affine shift and preserves
both norms. No partial Fourier transform is needed.
-/

namespace SedenionicHopf.SlicePlane

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  SliceFrames Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L : ℝ} {w : Source n → ℂ}

private theorem shift (a : Frame n) (θ : Source n) (p : ℝ × ℝ)
    (S : Set (Source n)) (B : Set (ℝ × ℝ)) (hb : MeasurableSet B)
    (h : ∀ z, θ + a.T (z-p) ∈ S ↔ z ∈ B) (f : Source n → ℝ) :
    (∫ z, S.indicator f (θ + a.T z)) = ∫ z in B, f (θ + a.T (z-p)) := by
  rw [← integral_sub_right_eq_self (fun z => S.indicator f (θ + a.T z)) p,
    ← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((h z).mpr hz)]
  · rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem (mt (h z).mp hz)]

/-- The same coefficient bound holds on every offset plane with
integrable spectral energy. Its L¹ term uses the full input norm. -/
theorem bound (a : Frame n) (hR : 20 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/8)
    (hw : Integrable w) (θ : Source n) (hθ : θ ∈ ball 0 (R/4))
    (hi : Integrable (fun z => ‖𝓕 w (θ + a.T z)‖^2)) :
    (∫ z, (enlarged R l j).indicator (fun ξ => ‖𝓕 w ξ‖^2) (θ + a.T z)) ≤
      1280000 * Real.sqrt (1+j+L) / R * (∫ x, ‖w x‖)^2 +
      32 * ∫ z, (outside R l L).indicator (fun ξ => ‖𝓕 w ξ‖^2) (θ + a.T z) := by
  obtain ⟨p,hp⟩ := a.center θ
  let t := ‖θ - a.T p‖^2 / l^2
  have ht : t ≤ R^2/16 := by
    have he := hp p
    rw [sub_self,map_zero,add_zero] at he
    refine (div_le_self (sq_nonneg _) (one_le_pow₀ hl (n := 2))).trans ?_
    linarith only [he, sq_nonneg p.1, sq_nonneg p.2,
      pow_le_pow_left₀ (norm_nonneg θ) (mem_ball_zero_iff.mp hθ).le 2]
  obtain ⟨r,i,b,hr,hi₀,hi',hb,hb',h₁,h₂,h₃⟩ :=
    SliceRadius.adjust hR hj hj' hL hL' (by unfold t; positivity) ht
  have ha (z : ℝ × ℝ) :
      θ + a.T (z-p) ∈ enlarged R l j ↔ z ∈ RestrictCover.annulus r l i := by
    simp only [enlarged, RestrictCover.annulus, Set.mem_setOf_eq, hp z, add_div]
    unfold t at h₁
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h',h₁]
  have he (z : ℝ × ℝ) :
      θ + a.T (z-p) ∈ outside R l L ↔ z ∈ RestrictArc.exterior r l b := by
    simp only [outside, RestrictArc.exterior, Set.mem_setOf_eq, hp z, add_div]
    unfold t at h₂
    constructor <;> intro h <;> linarith only [h,h₂]
  rw [shift a θ p _ _ (RestrictCover.measurableSet_annulus r l i) ha,
    shift a θ p _ _ (RestrictCover.measurableSet_exterior r l b) he]
  obtain ⟨g,h,U,hg,hh,hU,hF⟩ := RestrictModulation.representation hw
  refine (RestrictIntegral.bound hr hl hl' hi₀ hi' hb hb' (fun z => U (a.T z)) g
    (U (θ - a.T p) h) (by intros; simp only [map_add,hU]) hg (by rw [LinearIsometryEquiv.norm_map,hh])
    (fun z => 𝓕 w (θ + a.T (z-p))) ?_ (hi.comp_sub_right p)).trans
      (add_le_add (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) le_rfl)
  intro z
  dsimp only
  rw [hU, hF, map_sub, add_comm (a.T z), sub_add_eq_add_sub, add_sub_assoc]

end
end SedenionicHopf.SlicePlane
