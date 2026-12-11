import SedenionicHopf.PacketChart

/-!
# Jacobian of normalized packet coordinates
-/

namespace SedenionicHopf.PacketRescale

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem scale {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℂ) :
    (∫ z, g z) = (R⁻¹ : ℝ) • ∫ z : ℝ × ℝ, g (z.1/R,z.2) := by
  let F : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prodMap (R⁻¹ • LinearMap.id) LinearMap.id
  have hd : LinearMap.det F = R⁻¹ := by
    simp [F, LinearMap.det_prodMap, LinearMap.det_smul]
  have he (x : ℝ × ℝ) : F x = (x.1/R,x.2) := by
    simp [F, div_eq_mul_inv, mul_comm]
  have hi : Function.Injective F := by
    intro x y h
    rw [he,he,Prod.mk.injEq] at h
    exact Prod.ext ((div_left_inj' hR.ne').mp h.1) h.2
  have emb : MeasurableEmbedding F := F.continuous_of_finiteDimensional.measurableEmbedding hi
  have h := emb.integral_map (μ := volume) g
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; positivity),
    hd,inv_inv,abs_of_pos hR,integral_smul_measure,ENNReal.toReal_ofReal hR.le] at h
  simp_rw [he] at h
  rw [← h,inv_smul_smul₀ hR.ne']

/-- Change variables from a physical frequency to the two normalized
real coordinates, identified with the complex plane. -/
theorem rescale (θ : Source 1) (hθ : ‖θ‖ = 1) {R : ℝ} (hR : 0 < R) (r : ℝ)
    (f : Source 1 → ℂ) :
    (∫ ξ, f ξ) = (R⁻¹ : ℝ) • ∫ z : ℂ, f (point R r θ z) := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have he := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hc := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hm.integral_comp he f, ← integral_add_left_eq_self (fun z => f (A z)) (r,0),
    scale hR (fun z => f (A ((r,0)+z))),
    ← hc.integral_comp' (fun z => f (point R r θ z))]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [ha, Prod.fst_add, Prod.snd_add, zero_add]
  rfl

end
end SedenionicHopf.PacketRescale
