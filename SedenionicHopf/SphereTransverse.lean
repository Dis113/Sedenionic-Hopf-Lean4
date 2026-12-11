import SedenionicHopf.OuterCapProjection
import SedenionicHopf.HopfCapChart
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# Orthogonal splitting of the transverse energy measure in 20.19

Push the positive measure with density ‖F‖² forward by the transverse
projection. Its characters are Hilbert space inner products against
transverse modulations. These modulations preserve both parts of the
half-space decomposition, so character uniqueness gives an exact
splitting of finite measures. This also covers singular pushforwards
without choosing coordinates on the transverse hyperplane.
-/

namespace SedenionicHopf.SphereTransverse

open MeasureTheory Filter EuclideanWirtinger HopfCapChart FourierPositive
  OuterProjection OuterCapProjection OuterCapModulation
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Energy pushed to the transverse hyperplane in ambient coordinates. -/
def energy (θ : E) (F : L²) : Measure E :=
  (volume.withDensity (fun x => ENNReal.ofReal (‖F x‖ ^ 2))).map (transverse θ)

instance energy_finite (θ : E) (F : L²) : IsFiniteMeasure (energy θ F) := by
  haveI := isFiniteMeasure_withDensity_ofReal (Lp.memLp F).norm.integrable_sq.2
  unfold energy
  infer_instance

private theorem energy_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (θ : E) (F : L²) {φ : E → Y} (hφ : Measurable φ) :
    (∫ z, φ z ∂energy θ F) = ∫ x, ‖F x‖ ^ 2 • φ (transverse θ x) := by
  have ht : Measurable (transverse θ) := by unfold transverse; fun_prop
  have hm : Measurable (fun x => ENNReal.ofReal (‖F x‖ ^ 2)) :=
    ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2).ennreal_ofReal
  rw [energy, integral_map ht.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem phase_transverse (θ x y : E) :
    phase (transverse θ x) y = phase x (transverse θ y) := by
  simp only [phase, transverse, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm θ y, mul_comm ⟪x,θ⟫]

private theorem character (θ : E) (F : L²) (y : E) :
    (∫ z, phase z y ∂energy θ F) = (inner F (modulate (transverse θ y) F) : ℂ) := by
  have hm : Continuous (fun z : E => phase z y) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner (continuous_const (y := y))))
  rw [energy_integral θ F hm.measurable, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modulate_ae (transverse θ y) F] with x hx
  have h : (inner (F x) (F x) : ℂ) = (‖F x‖ : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [hx, phase_transverse, ← smul_eq_mul, inner_smul_right, h, Complex.real_smul,
    Complex.ofReal_pow, mul_comm]

private theorem mod_sub (y : E) (F G : L²) :
    modulate y (F - G) = modulate y F - modulate y G := by
  apply Lp.ext
  filter_upwards [modulate_ae y (F - G), modulate_ae y F, modulate_ae y G,
    Lp.coeFn_sub F G, Lp.coeFn_sub (modulate y F) (modulate y G)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, h₅, Pi.sub_apply, Pi.sub_apply, h₂, h₃, mul_sub]

private theorem split_inner (θ : E) (F G : L²) :
    (inner F G : ℂ) = (inner (project θ F) (project θ G) : ℂ) +
      (inner (F - project θ F) (G - project θ G) : ℂ) := by
  have h₂ : (inner (F - project θ F) (project θ G) : ℂ) = 0 := by
    rw [← inner_conj_symm, project_orthogonal, map_zero]
  rw [inner_sub_left] at h₂
  rw [inner_sub_left, project_orthogonal, sub_zero, inner_sub_right]
  rw [sub_eq_zero.mp h₂, add_comm, sub_add_cancel]

private theorem split_of_characters {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ ν ρ : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ∀ y : V, (∫ z, phase z y ∂μ) = (∫ z, phase z y ∂ν) + ∫ z, phase z y ∂ρ) :
    μ = ν + ρ := by
  refine ext_of_integral_char_eq Real.continuous_fourierChar Real.fourierChar_ne_one
    (V := V) (W := V) (L := bilinFormOfRealInner) ?_ ?_ ?_
  · exact fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact continuous_inner
  intro y
  rw [integral_add_measure (BoundedContinuousFunction.integrable ν _)
    (BoundedContinuousFunction.integrable ρ _)]
  exact h y

/-- Positive and complementary half-spaces split the energy on every
transversely measurable region. -/
theorem split {θ : E} (hθ : ‖θ‖ = 1) (F : L²) :
    energy θ F = energy θ (project θ F) + energy θ (F - project θ F) := by
  apply split_of_characters
  intro y
  have hy : ⟪transverse θ y, θ⟫ = 0 := by
    rw [transverse, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ]
    ring
  rw [character, character, character, mod_sub, commute hy]
  exact split_inner θ F (modulate (transverse θ y) F)

private theorem weighted_integral {θ : E} (F : L²) {P : E → ℝ}
    (hm : Measurable P) (ht : ∀ x, P (transverse θ x) = P x) :
    (∫ x, P x * ‖F x‖ ^ 2) = ∫ z, P z ∂energy θ F := by
  rw [energy_integral θ F hm]
  simp only [smul_eq_mul, ht, mul_comm]

/-- Directional projection is contractive with every bounded nonnegative
measurable weight constant along the projection direction. -/
theorem contract {θ : E} (hθ : ‖θ‖ = 1) (F : L²) {P : E → ℝ} {B : ℝ}
    (hm : Measurable P) (h0 : ∀ x, 0 ≤ P x) (hb : ∀ x, P x ≤ B)
    (ht : ∀ x, P (transverse θ x) = P x) :
    (∫ x, P x * ‖project θ F x‖ ^ 2) ≤ ∫ x, P x * ‖F x‖ ^ 2 := by
  have hi : Integrable P (energy θ F) :=
    (integrable_const B).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hb x)
  rw [weighted_integral _ hm ht, weighted_integral _ hm ht]
  refine integral_mono_measure ?_ (Eventually.of_forall h0) hi
  rw [split hθ F]
  exact Measure.le_add_right le_rfl

end
end SedenionicHopf.SphereTransverse
