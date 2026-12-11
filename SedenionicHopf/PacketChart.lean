import SedenionicHopf.Packet

/-!
# Orthonormal coordinates in the packet direction
-/

namespace SedenionicHopf.PacketChart

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private def iso (θ : Source 1) (hθ : ‖θ‖ = 1) : ℂ →ₗᵢ[ℝ] Source 1 where
  toFun z := z.re • θ + z.im • J θ
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' t z := by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖z.re • θ + z.im • J θ‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Complex.sq_norm, Complex.normSq_apply]
    simp only [J, ComplexStructure.norm_J, ComplexStructure.inner_self_J, hθ,
      Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    ring

/-- The Cartesian chart has Jacobian one. -/
theorem chart (θ : Source 1) (hθ : ‖θ‖ = 1) :
    ∃ A : (ℝ × ℝ) ≃ₗ[ℝ] Source 1, MeasurePreserving A volume volume ∧
      ∀ z, A z = z.1 • θ + z.2 • J θ := by
  have hd : Module.finrank ℝ ℂ = Module.finrank ℝ (Source 1) := by
    rw [Complex.finrank_real_complex, BargmannInput.dim, mul_one]
  let e := LinearIsometryEquiv.ofSurjective (iso θ hθ)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (iso θ hθ).toLinearMap) hd).mp (iso θ hθ).injective)
  refine ⟨Complex.equivRealProdLm.symm.trans e.toLinearEquiv, ?_, fun z => rfl⟩
  exact e.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm

theorem expand (θ : Source 1) (hθ : ‖θ‖ = 1) (x : Source 1) :
    ⟪x,θ⟫ • θ + ⟪x,J θ⟫ • J θ = x := by
  obtain ⟨A,_,ha⟩ := chart θ hθ
  obtain ⟨z,rfl⟩ := A.surjective x
  rw [ha]
  have ho : ⟪J θ,θ⟫ = 0 := (real_inner_comm θ _).trans ((ComplexStructure.canonical 1).inner_self_J θ)
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ho, (ComplexStructure.canonical 1).inner_self_J, J.norm_map,
    hθ, one_pow, mul_one, mul_zero, zero_add, add_zero]

theorem sq (θ : Source 1) (hθ : ‖θ‖ = 1) (x : Source 1) :
    ‖x‖^2 = ⟪x,θ⟫^2 + ⟪x,J θ⟫^2 := by
  calc
    _ = ⟪x, ⟪x,θ⟫ • θ + ⟪x,J θ⟫ • J θ⟫ := by rw [expand θ hθ,real_inner_self_eq_norm_sq]
    _ = _ := by rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,_root_.sq,_root_.sq]

end
end SedenionicHopf.PacketChart
