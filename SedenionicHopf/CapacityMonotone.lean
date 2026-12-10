import SedenionicHopf.ProjectiveCapacity

/-!
# Monotonicity of projective capacity in the target dimension

A complex linear isometric inclusion of the homogeneous coordinates
preserves the actual Fubini--Study metric of each local lift. Consequently
the translated averages agree at every radius before either supremum or
upper limit is taken.
-/

namespace SedenionicHopf.CapacityMonotone

open Filter Metric MeasureTheory
open EuclideanWirtinger UniformProjectiveChart ProjectiveMetric
  ProjectiveCapacity DirectionalFubiniStudy

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d D : ℕ}

/-- Isometrically include the first d complex coordinate directions. -/
theorem exists_isometry (hd : d ≤ D) : Nonempty (Source d →ₗᵢ[ℂ] Source D) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let v := (EuclideanSpace.basisFun (Fin D) ℂ) ∘ Fin.castLE hd
  have hv : Orthonormal ℂ v :=
    (EuclideanSpace.basisFun (Fin D) ℂ).orthonormal.comp _ (Fin.castLE_injective hd)
  let L : Source d →ₗ[ℂ] Source D := b.toBasis.constr ℂ v
  have hb : Orthonormal ℂ b.toBasis := by simp
  have hL : L ∘ b.toBasis = v := by
    funext i
    exact b.toBasis.constr_basis ℂ v i
  exact ⟨L.isometryOfOrthonormal hb (hL.symm ▸ hv)⟩

/-- The directional Gram expression is unchanged under an isometric inclusion. -/
theorem directionalMetric_isometry (L : Source d →ₗᵢ[ℂ] Source D)
    {F : Source n → Source d} {x : Source n} (hF : DifferentiableAt ℂ F x)
    (u : Source n) : directionalMetric (L ∘ F) x u = directionalMetric F x u := by
  have hderiv : fderiv ℂ (L ∘ F) x = L.toContinuousLinearMap.comp (fderiv ℂ F x) :=
    (L.toContinuousLinearMap.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  simp only [directionalMetric, hderiv, ContinuousLinearMap.comp_apply, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, L.norm_map, L.inner_map_map]

/-- Postcomposition with the induced map on lines preserves both local
contractivity and the pointwise intrinsic energy. -/
theorem contractive_energy_isometry (L : Source d →ₗᵢ[ℂ] Source D)
    {f : Source n → Projectivization ℂ (Source d)} {x : Source n}
    (hf : HasContractiveMetricAt f x) :
    let g := Projectivization.map L.toLinearMap L.injective ∘ f
    HasContractiveMetricAt g x ∧ energy g x = energy f x := by
  let g := Projectivization.map L.toLinearMap L.injective ∘ f
  obtain ⟨U, hU, hx, F, hF, hF0, hrep, hc⟩ := hf
  have hd : DifferentiableOn ℂ (L ∘ F) U :=
    L.toContinuousLinearMap.differentiable.comp_differentiableOn hF
  have h0 : ∀ y ∈ U, (L ∘ F) y ≠ 0 := by
    intro y hy
    exact (map_ne_zero_iff L L.injective).mpr (hF0 y hy)
  have hr : ∀ y (hy : y ∈ U), Projectivization.mk ℂ ((L ∘ F) y) (h0 y hy) = g y := by
    intro y hy
    dsimp only [g, Function.comp_apply]
    rw [← hrep y hy]
    rfl
  have he := directionalMetric_isometry L (hF.differentiableAt (hU.mem_nhds hx))
  change HasContractiveMetricAt g x ∧ energy g x = energy f x
  constructor
  · refine ⟨U, hU, hx, L ∘ F, hd, h0, hr, fun u => ?_⟩
    rw [he]
    exact hc u
  · rw [energy, energy, projectiveDeficit_eq_of_lift hU hx hd h0 hr,
      projectiveDeficit_eq_of_lift hU hx hF hF0 hrep]
    simp only [HermitianTraceBound.energyDensity, he]

private theorem limsup_le_one [NeZero n] {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasContractiveMetricAt f x) : limsup (maximalAverage f) atTop ≤ 1 := by
  have h := limsup_maximalAverage_le hf (δ := 0) (L := 1) zero_lt_one
    (fun _ => div_nonneg
      (integral_nonneg (fun y => projectiveDeficit_nonneg (hf y))) measureReal_nonneg)
  simpa using h

/-- Increasing the number of homogeneous coordinates can only increase
the projective capacity. -/
theorem capacity_mono (n : ℕ) [NeZero n] {d D : ℕ} (hd : d ≤ D) :
    capacity n d ≤ capacity n D := by
  obtain ⟨L⟩ := exists_isometry hd
  refine Real.iSup_le ?_ (capacity_nonneg n D)
  intro f
  let g := Projectivization.map L.toLinearMap L.injective ∘ f.val
  have hg : ∀ x, HasContractiveMetricAt g x :=
    fun x => (contractive_energy_isometry L (f.property x)).1
  have he : energy g = energy f.val :=
    funext fun x => (contractive_energy_isometry L (f.property x)).2
  have hm : maximalAverage g = maximalAverage f.val := by
    funext R
    rw [maximalAverage, maximalAverage, he]
  let M := {p : Source n → Projectivization ℂ (Source D) // ∀ x, HasContractiveMetricAt p x}
  have hb : BddAbove (Set.range (fun p : M => limsup (maximalAverage p.val) atTop)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact limsup_le_one p.property
  rw [← hm]
  exact le_ciSup hb (⟨g, hg⟩ : M)

end
end SedenionicHopf.CapacityMonotone
