import SedenionicHopf.RestrictIntegral
import SedenionicHopf.RestrictPlane
import SedenionicHopf.RestrictModulation
import SedenionicHopf.ParsevalL1

/-!
# Planar Fourier restriction in the proof of Theorem 20.14

The argument works on any two-dimensional real inner product space.
An integrable input with square-integrable Fourier transform suffices.
The constants are uniform in the shift of the grid, the annulus index
and the exterior cutoff.
-/

namespace SedenionicHopf.Chapter20Restriction

open MeasureTheory
open scoped FourierTransform

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {R l j L : ℝ}

/-- The enlarged frequency annulus Aⱼ⁺. -/
def enlarged (R l j : ℝ) : Set E :=
  {ξ | j - 10 ≤ R^2 - ‖ξ‖^2 / l^2 ∧ R^2 - ‖ξ‖^2 / l^2 ≤ j + 11}

/-- The exterior error region E_L. -/
def outside (R l L : ℝ) : Set E :=
  {ξ | R^2 + L < ‖ξ‖^2 / l^2}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_enlarged (R l j : ℝ) : MeasurableSet (enlarged R l j : Set E) := by
  have hm : Measurable (fun ξ : E => R^2 - ‖ξ‖^2 / l^2) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_outside (R l L : ℝ) : MeasurableSet (outside R l L : Set E) :=
  measurableSet_lt measurable_const (by fun_prop : Measurable (fun ξ : E => ‖ξ‖^2 / l^2))

/-- The planar estimate for L¹ data with finite spectral energy. -/
theorem integrable_bound (hd : Module.finrank ℝ E = 2)
    (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    {w : E → ℂ} (hw : Integrable w) (hi : Integrable (fun ξ => ‖𝓕 w ξ‖^2)) :
    (∫ ξ in enlarged R l j, ‖𝓕 w ξ‖^2) ≤
      640000 * Real.sqrt (1+j+L) / R * (∫ x, ‖w x‖)^2 +
      32 * ∫ ξ in outside R l L, ‖𝓕 w ξ‖^2 := by
  obtain ⟨T,hm,hn⟩ := RestrictPlane.chart hd
  have hemb : MeasurableEmbedding T := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have ha : T ⁻¹' enlarged R l j = RestrictCover.annulus R l j := by
    ext x
    simp only [Set.mem_preimage, enlarged, RestrictCover.annulus, Set.mem_setOf_eq, hn]
  have he : T ⁻¹' outside R l L = RestrictArc.exterior R l L := by
    ext x
    simp only [Set.mem_preimage, outside, RestrictArc.exterior, Set.mem_setOf_eq, hn]
  rw [← hm.setIntegral_preimage_emb hemb _ (enlarged R l j),
    ← hm.setIntegral_preimage_emb hemb _ (outside R l L), ha, he]
  obtain ⟨g,h,U,hg,hh,hU,hF⟩ := RestrictModulation.representation hw
  exact RestrictIntegral.bound hR hl hl' hj hj' hL hL' (fun z => U (T z)) g h
    (by intros; simp only [map_add, hU]) hg hh (fun z => 𝓕 w (T z)) (fun z => hF (T z))
    ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi)

/-- Equation `restrict33` for every Schwartz function, with explicit absolute
constants. The indices j and L may be real. -/
theorem restrict33 (hd : Module.finrank ℝ E = 2)
    (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (w : SchwartzMap E ℂ) :
    (∫ ξ in enlarged R l j, ‖𝓕 w ξ‖^2) ≤
      640000 * Real.sqrt (1+j+L) / R * (∫ x, ‖w x‖)^2 +
      32 * ∫ ξ in outside R l L, ‖𝓕 w ξ‖^2 :=
  integrable_bound hd hR hl hl' hj hj' hL hL' w.integrable
    (ParsevalL1.integrable_fourier_norm_sq w.integrable (FourierPositive.fourier_integrable w))

end
end SedenionicHopf.Chapter20Restriction
