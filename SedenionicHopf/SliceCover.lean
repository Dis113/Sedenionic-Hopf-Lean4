import SedenionicHopf.SliceVolume
import SedenionicHopf.Chapter20MeanDeficit

/-!
# Recovering the full energy from finitely many planes

Every frequency in the support has at least one section of area
at least cR². The sum of the area-weighted integrals therefore
controls the original integral, without a measurable choice of plane.
-/

namespace SedenionicHopf.SliceCover

open MeasureTheory EuclideanWirtinger SliceFrames

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Integrate the pointwise covering inequality and use the uniform bound
for the contribution of each plane. -/
theorem bound {n : ℕ} {R M : ℝ} {f : Source n → ℝ} (s : Finset (Frame n))
    (hs : ∀ ξ : Source n, ∃ a ∈ s, ∃ p : ℝ × ℝ, ‖ξ - a.T p‖ ≤ ‖ξ‖ / 100)
    (hr : 0 < R) (hi : Integrable f) (hn : ∀ ξ, 0 ≤ f ξ)
    (hb : ∀ ξ, 3*R < ‖ξ‖ → f ξ = 0)
    (h : ∀ a ∈ s, Integrable (fun ξ => volume.real (SliceVolume.sectionSet a R ξ) * f ξ) ∧
      (∫ ξ, volume.real (SliceVolume.sectionSet a R ξ) * f ξ) ≤ M) :
    SliceVolume.c * R^2 * (∫ ξ, f ξ) ≤ (s.card : ℝ) * M := by
  classical
  let g (a : Frame n) (ξ : Source n) := volume.real (SliceVolume.sectionSet a R ξ) * f ξ
  have hg (a) (ha : a ∈ s) : Integrable (g a) := (h a ha).1
  have hp (ξ : Source n) : SliceVolume.c * R^2 * f ξ ≤ ∑ a ∈ s, g a ξ := by
    by_cases hξ : ‖ξ‖ ≤ 3*R
    · obtain ⟨a, ha, hclose⟩ := hs ξ
      exact (mul_le_mul_of_nonneg_right (SliceVolume.lower a hr ξ hξ hclose) (hn ξ)).trans
        (Finset.single_le_sum (f := fun b => g b ξ)
          (fun _ _ => mul_nonneg measureReal_nonneg (hn ξ)) ha)
    · simp [g, hb ξ (lt_of_not_ge hξ)]
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul _) (integrable_finset_sum s hg) hp).trans ?_
  rw [integral_finset_sum s hg]
  calc
    _ ≤ ∑ _a ∈ s, M := Finset.sum_le_sum fun a ha => (h a ha).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end
end SedenionicHopf.SliceCover
