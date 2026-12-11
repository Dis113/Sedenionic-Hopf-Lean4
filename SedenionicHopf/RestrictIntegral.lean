import SedenionicHopf.RestrictGrid
import SedenionicHopf.RestrictCover

/-!
# Integrating the planar exterior estimate

Integration over translations gives the cell area on the main term.
The exterior term has no area factor, and is invariant under all four
changes of chart.
-/

namespace SedenionicHopf.RestrictIntegral

open MeasureTheory RestrictArc RestrictCover
open scoped InnerProductSpace

variable {R l j L : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem one_arc (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (U : (ℝ × ℝ) → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    {A : ℝ} (hg : ‖g‖^2 = A) (hh : ‖h‖^2 = A)
    (F : ℝ × ℝ → ℂ) (hF : ∀ a, ⟪U a h, g⟫_ℂ = F a)
    (hi : Integrable (fun z => ‖F z‖^2)) :
    (∫ z in arc R l j, ‖F z‖^2) ≤
      spacing j L * (200/R) * (8 * A^2) + 8 * ∫ z in exterior R l L, ‖F z‖^2 := by
  have hr : 0 < R := by linarith
  have ha := measurableSet_arc R l j
  have he := measurableSet_exterior R l L
  have hn (B : Set (ℝ × ℝ)) (x : ℝ × ℝ) : 0 ≤ B.indicator (fun z => ‖F z‖^2) x :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [← integral_indicator ha, ← integral_indicator he]
  exact RestrictAverage.transfer (spacing_pos hj hL) (by positivity)
    (hi.indicator ha) (hi.indicator he) (hn _) (hn _)
    (RestrictGrid.bound hR hl hl' hj hj' hL hL' U g h hU hg hh F hF)

/-- The annular inequality for a square-integrable matrix coefficient. -/
theorem bound (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (U : (ℝ × ℝ) → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    {A : ℝ} (hg : ‖g‖^2 = A) (hh : ‖h‖^2 = A)
    (F : ℝ × ℝ → ℂ) (hF : ∀ a, ⟪U a h, g⟫_ℂ = F a)
    (hi : Integrable (fun z => ‖F z‖^2)) :
    (∫ z in annulus R l j, ‖F z‖^2) ≤
      640000 * Real.sqrt (1+j+L) / R * A^2 + 32 * ∫ z in exterior R l L, ‖F z‖^2 := by
  let C := spacing j L * (200/R) * (8 * A^2) + 8 * ∫ z in exterior R l L, ‖F z‖^2
  refine (RestrictCover.bound (C := C) hR hl hj' hi (fun _ => sq_nonneg _) ?_).trans_eq ?_
  · intro T hm hn
    have hE : T ⁻¹' exterior R l L = exterior R l L := by
      ext x
      simp only [Set.mem_preimage, RestrictArc.exterior, Set.mem_setOf_eq, hn]
    have hemb : MeasurableEmbedding T := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have he := hm.setIntegral_preimage_emb hemb (fun z => ‖F z‖^2) (exterior R l L)
    rw [hE] at he
    unfold C
    rw [← he]
    exact one_arc hR hl hl' hj hj' hL hL' (fun z => U (T z)) g h
      (by intros; simp only [map_add, hU]) hg hh (fun z => F (T z)) (fun z => hF (T z))
      ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi)
  · unfold C spacing
    ring

end SedenionicHopf.RestrictIntegral
