import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Cartesian coordinates for the planar restriction estimate

The product norm on ℝ × ℝ is the maximum norm. The chart transports
Lebesgue measure and takes the sum of the coordinate squares to the
squared norm in the target inner product space.
-/

namespace SedenionicHopf.RestrictPlane

open MeasureTheory

/-- Orthonormal coordinates with the product Lebesgue normalization. -/
theorem chart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 2) :
    ∃ A : (ℝ × ℝ) ≃ₗ[ℝ] E, MeasurePreserving A volume volume ∧
      ∀ x, ‖A x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let e := Complex.isometryOfOrthonormal b
  refine ⟨Complex.equivRealProdLm.symm.trans e.toLinearEquiv, ?_, ?_⟩
  · exact e.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm
  · intro x
    change ‖e (Complex.equivRealProdLm.symm x)‖ ^ 2 = _
    rw [e.norm_map, Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rfl

end SedenionicHopf.RestrictPlane
