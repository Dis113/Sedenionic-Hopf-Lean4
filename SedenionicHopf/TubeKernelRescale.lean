import SedenionicHopf.TubeScale

/-!
# The exact Jacobian of a Hopf cap

Only the radial coordinate is scaled. Translation and the transverse
coordinates introduce no further factors into the volume measure.
-/

namespace SedenionicHopf.TubeKernelRescale

open MeasureTheory EuclideanWirtinger HopfCapChart
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

theorem rescale (θ : Source n) (hθ : ‖θ‖ = 1) {R : ℝ} (hR : 0 < R) (r : ℝ)
    (f : Source n → ℂ) :
    (∫ ξ, f ξ) = (R⁻¹ : ℝ) • ∫ z, f (point R r θ z) := by
  let F := TubeScale.dilate θ R⁻¹
  have hd : LinearMap.det F = R⁻¹ := TubeScale.det hθ _
  have hi : Function.Injective F := TubeScale.injective hθ (inv_pos.mpr hR)
  have emb : MeasurableEmbedding F := F.continuous_of_finiteDimensional.measurableEmbedding hi
  have h := emb.integral_map (μ := volume) (fun z => f (r • θ + z))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; positivity),
    hd,inv_inv,abs_of_pos hR,integral_smul_measure,ENNReal.toReal_ofReal hR.le,
    integral_add_left_eq_self] at h
  have he (z : Source n) : point R r θ z = r • θ + F z := by
    rw [point, add_smul, div_eq_mul_inv, mul_comm _ R⁻¹, add_assoc, TubeScale.apply]
  simp_rw [he]
  rw [← h, inv_smul_smul₀ hR.ne']

end
end SedenionicHopf.TubeKernelRescale
