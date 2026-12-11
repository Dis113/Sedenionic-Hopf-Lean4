import SedenionicHopf.OuterCapTransverse
import SedenionicHopf.OuterCapModulation
import SedenionicHopf.OuterProjection

/-!
# The directional projection contracts on almost every line

Transverse modulation commutes with the half-plane projection. Its
orthogonality relation therefore holds against every transverse character.
Fourier uniqueness in the transverse variable gives orthogonality along
almost every line, hence the required contraction.
-/

namespace SedenionicHopf.OuterCapProjection

open MeasureTheory Filter EuclideanWirtinger Packet OuterCapIntegral FourierPositive
  OuterProjection OuterProjectionFourier OuterCapModulation
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Any modulation in a direction perpendicular to the normal preserves
both half-spaces in frequency. -/
theorem commute {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {θ y : V} (hy : ⟪y,θ⟫ = 0) (f : Lp ℂ 2 (volume : Measure V)) :
    modulate y (project θ f) = project θ (modulate y f) := by
  apply fourier.injective
  apply Lp.ext
  have hs := (measurePreserving_sub_right (volume : Measure V) y).quasiMeasurePreserving
  filter_upwards [fourier_modulate_ae y (project θ f), fourier_modulate_ae y f,
    fourier_project_ae θ (modulate y f), hs.ae (fourier_project_ae θ f)]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, h₄, inner_sub_left, hy, sub_zero]

local notation "L²" => Lp ℂ 2 (volume : Measure (Source 1))

variable {θ : Source 1}

/-- The projection and its complementary projection are orthogonal on
almost every line parallel to the normal, even for distinct inputs. -/
theorem line_orthogonal (hθ : ‖θ‖ = 1) (f g : L²) :
    ∀ᵐ t : ℝ, (∫ s, (inner (project θ f (line θ t s))
      ((g - project θ g) (line θ t s)) : ℂ)) = 0 := by
  refine OuterCapTransverse.lines_zero hθ
    (L2.integrable_inner (𝕜 := ℂ) (project θ f) (g - project θ g)) ?_
  intro a
  have ho : ⟪J θ,θ⟫ = 0 :=
    (real_inner_comm θ _).trans ((ComplexStructure.canonical 1).inner_self_J θ)
  have hy : ⟪a • J θ,θ⟫ = 0 := by rw [real_inner_smul_left, ho, mul_zero]
  have h := project_orthogonal θ (modulate (a • J θ) f) g
  rw [← commute hy, L2.inner_def] at h
  rw [← transform_volume, transform_eq]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [modulate_ae (a • J θ) (project θ f)] with x hx
  rw [hx, RCLike.inner_apply', RCLike.inner_apply', map_mul, mul_assoc]

private theorem line_ae (hθ : ‖θ‖ = 1) {p : Source 1 → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, p (line θ t s) := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have hs : MeasurePreserving (fun z : ℝ × ℝ => A z.swap)
      ((volume : Measure ℝ).prod volume) volume := hm.comp Measure.measurePreserving_swap
  have ht := Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae hp)
  simpa only [ha, line, Prod.swap_prod_mk] using ht

private theorem line_integrable (hθ : ‖θ‖ = 1) {E : Type*} [NormedAddCommGroup E]
    {u : Source 1 → E} (hu : Integrable u) :
    ∀ᵐ t : ℝ, Integrable fun s => u (line θ t s) := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have he : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have ht : Integrable (u ∘ A) ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb he).mpr hu
  simpa only [Function.comp_apply, ha, line] using ht.prod_left_ae

/-- Almost-everywhere line contraction for the actual Fourier multiplier.
The input representative may be modified on a null set. -/
theorem contract (hθ : ‖θ‖ = 1) {f : L²} {H : Source 1 → ℝ}
    (hf : ∀ᵐ x, f x = (H x : ℂ)) : Contract θ (project θ f) H := by
  let w := project θ f
  let u (x : Source 1) : ℂ := inner (w x) ((f-w) x)
  have hi : Integrable u := L2.integrable_inner (𝕜 := ℂ) w (f-w)
  have hw : Integrable (fun x => ‖w x‖^2) := (Lp.memLp w).norm.integrable_sq
  have hh : Integrable (fun x => H x^2) := by
    refine (Lp.memLp f).norm.integrable_sq.congr ?_
    filter_upwards [hf] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb : ∀ᵐ x, ‖w x‖^2 + 2 * (u x).re ≤ H x^2 := by
    filter_upwards [Lp.coeFn_sub f w, hf] with x hx hx'
    have he := norm_add_sq (𝕜 := ℂ) (w x) ((f-w) x)
    rw [show w x + (f-w) x = f x by rw [hx, Pi.sub_apply, add_sub_cancel],
      hx', Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm
  filter_upwards [line_integrable hθ hi, line_integrable hθ hw, line_integrable hθ hh,
    line_orthogonal hθ f f, line_ae hθ hb] with t hu hw' hh' hz ht
  have he : (∫ s, u (line θ t s)) = 0 := hz
  have hv : (∫ s, ‖w (line θ t s)‖^2 + 2 * RCLike.re (u (line θ t s))) ≤
      ∫ s, H (line θ t s)^2 :=
    integral_mono_ae (hw'.add (hu.re.const_mul 2)) hh' ht
  rw [integral_add hw' (hu.re.const_mul 2), integral_const_mul,
    integral_re hu, he, show RCLike.re (0 : ℂ) = 0 by rfl, mul_zero, add_zero] at hv
  exact hv

open PacketConvolution OuterWindow

/-- The angular correction estimate for one packet and one center, with
the projection fixed to be the positive directional Fourier projection. -/
theorem weighted {M L : ℝ} (hM : 0 ≤ M) {χ : Source 1 → ℝ}
    (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ f : Source 1 → ℂ, Integrable f → (∀ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ (y : Source 1) (g : L²) (H : Source 1 → ℝ),
      let B := conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2)
      (∀ᵐ x, g x = (H x : ℂ)) →
      Integrable (fun x => bracket R y x ^ 12 * B x * H x ^ 2) →
      Integrable (fun x => χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2 * ‖project θ g x‖^2) ∧
      (∫ x, χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2 * ‖project θ g x‖^2) ≤
        C * ∫ x, bracket R y x ^ 12 * B x * H x ^ 2 := by
  obtain ⟨C,hC,hb⟩ := OuterCapIntegral.weighted hM hm hχ
  refine ⟨C,hC,?_⟩
  intro R hR r θ hθ f hf hs y g H B hg hi
  refine hb hR r θ hθ f hf hs y _ H (Lp.memLp _).norm.integrable_sq ?_
    (contract hθ hg) hi
  refine (Lp.memLp g).norm.integrable_sq.congr ?_
  filter_upwards [hg] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end
end SedenionicHopf.OuterCapProjection
