import SedenionicHopf.OuterProjectionConj

/-!
# Directional Fourier projections for Lemma 20.18

The projection is defined on the whole complex `L²` space. For a nonzero
normal the boundary is Haar-null, so a real input is recovered by adding
the projection and its complex conjugate.
-/

namespace SedenionicHopf.OuterProjection

noncomputable section
open MeasureTheory Filter OuterProjectionFourier OuterProjectionConj
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

private def cut {s : Set V} (hs : MeasurableSet s) (f : L²) : L² :=
  ((Lp.memLp f).indicator hs).toLp _

private theorem cut_ae {s : Set V} (hs : MeasurableSet s) (f : L²) :
    ⇑(cut hs f) =ᵐ[volume] s.indicator f := ((Lp.memLp f).indicator hs).coeFn_toLp

private theorem cut_le {s : Set V} (hs : MeasurableSet s) (f : L²) : ‖cut hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae hs f] with ξ h
  rw [h]
  exact norm_indicator_le_norm_self _ _

private def cutL {s : Set V} (hs : MeasurableSet s) : L² →L[ℂ] L² := by
  let T : L² →ₗ[ℂ] L² := {
    toFun := cut hs
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [cut_ae hs (f+g), Lp.coeFn_add f g, Lp.coeFn_add (cut hs f) (cut hs g),
        cut_ae hs f, cut_ae hs g] with ξ h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₃, Pi.add_apply, h₄, h₅]
      by_cases h : ξ ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, h₂]
        rfl
      · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h,
          Set.indicator_of_not_mem h, zero_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [cut_ae hs (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (cut hs f),
        cut_ae hs f] with ξ h₁ h₂ h₃ h₄
      rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₄]
      by_cases h : ξ ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, h₂]
        rfl
      · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h, smul_zero] }
  exact T.mkContinuous 1 (fun f ↦ (cut_le hs f).trans_eq (one_mul _).symm)

omit [FiniteDimensional ℝ V] in
private theorem half_measurable (θ : V) : MeasurableSet {ξ | 0 < ⟪ξ, θ⟫} :=
  (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet

/-- Orthogonal Fourier projection onto the open half-space with normal `θ`. -/
def project (θ : V) : L² →L[ℂ] L² :=
  fourier.symm.toLinearIsometry.toContinuousLinearMap ∘L cutL (half_measurable θ) ∘L
    fourier.toLinearIsometry.toContinuousLinearMap

private theorem fourier_project (θ : V) (f : L²) :
    fourier (project θ f) = cut (half_measurable θ) (fourier f) :=
  fourier.apply_symm_apply _

theorem fourier_project_ae (θ : V) (f : L²) :
    ∀ᵐ ξ, fourier (project θ f) ξ = if 0 < ⟪ξ, θ⟫ then fourier f ξ else 0 := by
  rw [fourier_project]
  filter_upwards [cut_ae (half_measurable θ) (fourier f)] with ξ h
  simpa only [Set.indicator, Set.mem_setOf_eq] using h

theorem norm_project_le (θ : V) (f : L²) : ‖project θ f‖ ≤ ‖f‖ := by
  rw [← fourier.norm_map (project θ f), fourier_project, ← fourier.norm_map f]
  exact cut_le _ _

theorem project_project (θ : V) (f : L²) : project θ (project θ f) = project θ f := by
  apply fourier.injective
  apply Lp.ext
  filter_upwards [fourier_project_ae θ (project θ f), fourier_project_ae θ f] with ξ h₁ h₂
  rw [h₁]
  split
  · rfl
  · exact (h₂.trans (if_neg ‹_›)).symm

theorem project_orthogonal (θ : V) (f g : L²) :
    (inner (project θ f) (g - project θ g) : ℂ) = 0 := by
  rw [← fourier.inner_map_map, map_sub, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [fourier_project_ae θ f, fourier_project_ae θ g,
    Lp.coeFn_sub (fourier g) (fourier (project θ g))] with ξ h₁ h₂ h₃
  rw [h₁, h₃, Pi.sub_apply, h₂]
  split <;> simp

theorem ae_inner_ne_zero {θ : V} (hθ : θ ≠ 0) : ∀ᵐ ξ : V, ⟪ξ, θ⟫ ≠ 0 := by
  let K := LinearMap.ker ((innerₗ V).flip θ)
  have hK : K ≠ ⊤ := by
    intro h
    have hm : θ ∈ K := h.symm ▸ Submodule.mem_top
    exact (inner_self_ne_zero.mpr hθ) hm
  rw [ae_iff]
  simp only [not_ne_iff]
  exact Measure.addHaar_submodule volume K hK

/-- The two open half-spaces partition frequency space up to a null set. -/
theorem project_add_conjugate {θ : V} (hθ : θ ≠ 0) (f : L²) :
    project θ f + conjugate (project θ (conjugate f)) = f := by
  apply fourier.injective
  rw [map_add]
  apply Lp.ext
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_add (fourier (project θ f))
      (fourier (conjugate (project θ (conjugate f)))),
    fourier_project_ae θ f, fourier_conjugate_ae (project θ (conjugate f)),
    hn.ae (fourier_project_ae θ (conjugate f)), hn.ae (fourier_conjugate_ae f),
    ae_inner_ne_zero hθ] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, inner_neg_left, neg_neg]
  rcases lt_or_gt_of_ne h₆ with h | h
  · simp [not_lt_of_ge h.le, h]
  · simp [h, not_lt_of_ge h.le]

/-- For real `H`, `Re (Πθ H) = H / 2` almost everywhere. -/
theorem project_real_ae {θ : V} (hθ : θ ≠ 0) {f : L²} {H : V → ℝ}
    (hf : ∀ᵐ x, f x = (H x : ℂ)) : ∀ᵐ x, (project θ f x).re = H x / 2 := by
  have hc : conjugate f = f := by
    apply Lp.ext
    filter_upwards [conjugate_ae f, hf] with x h₁ h₂
    rw [h₁, h₂, Complex.conj_ofReal]
  have hs := project_add_conjugate hθ f
  rw [hc] at hs
  have ha := Lp.coeFn_add (project θ f) (conjugate (project θ f))
  rw [hs] at ha
  filter_upwards [ha, conjugate_ae (project θ f), hf] with x h₁ h₂ h₃
  rw [Pi.add_apply, h₂, h₃] at h₁
  have h := congrArg Complex.re h₁
  rw [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at h
  linarith

/-- Exact damping factor for the exponential used in the directional test. -/
theorem norm_exp_project_ae {θ : V} (hθ : θ ≠ 0) {f : L²} {H : V → ℝ}
    (hf : ∀ᵐ x, f x = (H x : ℂ)) :
    ∀ᵐ x, ‖Complex.exp (-2 * project θ f x)‖ = Real.exp (-H x) := by
  filter_upwards [project_real_ae hθ hf] with x hx
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, hx]
  ring

end
end SedenionicHopf.OuterProjection
