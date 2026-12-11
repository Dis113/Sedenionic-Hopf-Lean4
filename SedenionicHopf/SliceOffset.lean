import SedenionicHopf.SliceFubini
import SedenionicHopf.SlicePlane

/-!
# Integration of the planar estimate over all small shifts

The squared L¹ term costs the volume of the offset ball. In the
exterior term the section area costs at most a constant times R².
-/

namespace SedenionicHopf.SliceOffset

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  SliceFrames Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L : ℝ} {w : Source n → ℂ}

/-- Total band energy seen by one family of parallel planes. -/
theorem bound (a : Frame n) (hR : 20 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/8)
    (hw : Integrable w) (hi : Integrable (fun ξ => ‖𝓕 w ξ‖^2)) :
    let f := (enlarged R l j).indicator (fun ξ => ‖𝓕 w ξ‖^2)
    let v := fun ξ => volume.real (SliceVolume.sectionSet a R ξ) * f ξ
    Integrable v ∧ (∫ ξ, v ξ) ≤ volume.real (ball (0 : Source n) (R/4)) *
      (1280000 * Real.sqrt (1+j+L) / R * (∫ x, ‖w x‖)^2) +
      32 * (SliceVolume.C * R^2 * ∫ ξ in outside R l L, ‖𝓕 w ξ‖^2) := by
  intro f v
  let g := fun ξ => ‖𝓕 w ξ‖^2
  let e := (outside R l L).indicator g
  let B := ball (0 : Source n) (R/4)
  let M := 1280000 * Real.sqrt (1+j+L) / R * (∫ x, ‖w x‖)^2
  have hr : 0 < R := by linarith
  have hm : Measurable g := ((FourierPositive.continuous_transform hw).norm.pow 2).measurable
  have hn (S : Set (Source n)) (ξ) : 0 ≤ S.indicator g ξ :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hg := (SliceFubini.average a hr hm hi (fun _ => sq_nonneg _)).1
  have ha := measurableSet_enlarged (E := Source n) R l j
  have he := measurableSet_outside (E := Source n) R l L
  obtain ⟨_,hu,hv,huv⟩ := SliceFubini.average a hr (hm.indicator ha)
    (hi.indicator ha) (hn _)
  obtain ⟨_,ht,hk,htk⟩ := SliceFubini.average a hr (hm.indicator he)
    (hi.indicator he) (hn _)
  have hM : IntegrableOn (fun _ => M) B :=
    integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  have h₁ : (∫ θ in B, ∫ z, f (θ + a.T z)) ≤
      ∫ θ in B, M + 32 * ∫ z, e (θ + a.T z) := by
    refine integral_mono_ae hu (hM.add (ht.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,hg] with θ hθ hiθ
    exact SlicePlane.bound a hR hl hl' hj hj' hL hL' hw θ hθ hiθ
  refine ⟨hv,huv.symm.trans_le (h₁.trans ?_)⟩
  rw [integral_add hM (ht.const_mul _), setIntegral_const, smul_eq_mul, integral_const_mul,htk]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_indicator he, ← integral_const_mul]
  exact integral_mono hk ((hi.indicator he).const_mul _) fun ξ =>
    mul_le_mul_of_nonneg_right (SliceVolume.upper a hr ξ) (hn _ _)

end
end SedenionicHopf.SliceOffset
