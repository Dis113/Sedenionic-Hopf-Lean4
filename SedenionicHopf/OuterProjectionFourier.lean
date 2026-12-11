import SedenionicHopf.ParsevalL1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# The Euclidean Plancherel isometry

Smooth compactly supported tests give density of the Schwartz space by
orthogonality. Parseval and Fourier inversion on this domain extend to
a unitary automorphism of complex `L²`.
-/

namespace SedenionicHopf.OuterProjectionFourier

noncomputable section
open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

private def test (g : V → ℝ) (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : 𝓢(V, ℂ) := by
  let f := Complex.ofReal ∘ g
  have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hd
  have hk : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
  refine ⟨f, hs, fun k n ↦ ?_⟩
  let d := iteratedFDeriv ℝ n f
  have hd' : Continuous d := hs.continuous_iteratedFDeriv (mod_cast le_top)
  have hdc : IsCompact (tsupport d) := hk.iteratedFDeriv n
  obtain ⟨C, hC⟩ := hdc.bddAbove_image ((continuous_norm.pow k).mul hd'.norm).continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport d
  · exact le_trans (hC (Set.mem_image_of_mem _ hx)) (le_max_left _ _)
  · have hz : d x = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    change ‖x‖ ^ k * ‖d x‖ ≤ _
    rw [hz, norm_zero, mul_zero]
    exact le_max_right _ _

/-- Complex Schwartz functions are dense in Euclidean `L²`. -/
theorem dense_schwartz : DenseRange (fun f : 𝓢(V, ℂ) ↦ f.toLp 2 volume) := by
  let i := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)).toLinearMap
  let S := LinearMap.range i
  have hz : Sᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp f).locallyIntegrable (by norm_num))
    intro g hd hc
    let t := test g hd hc
    have ht := (S.mem_orthogonal f).mp hf (t.toLp 2 volume) ⟨t, rfl⟩
    rw [L2.inner_def] at ht
    refine Eq.trans (integral_congr_ae ?_) ht
    filter_upwards [t.coeFn_toLp 2 volume] with x hx
    rw [hx, RCLike.inner_apply']
    change g x • f x = conj (g x : ℂ) * f x
    rw [Complex.conj_ofReal, Complex.real_smul]
  change Dense (S : Set L²)
  rw [dense_iff_closure_eq, ← S.topologicalClosure_coe,
    ← S.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]
  rfl

/-- Plancherel on the dense domain, with the `L²` norm on both sides. -/
theorem norm_fourier_schwartz (f : 𝓢(V, ℂ)) :
    ‖((SchwartzMap.fourierTransformCLE ℂ) f).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := by
  have hnorm (g : 𝓢(V, ℂ)) : ‖g.toLp 2 volume‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hnorm, hnorm]
  exact (ParsevalL1.integral_norm_sq_eq f.continuous f.integrable
    ((SchwartzMap.fourierTransformCLE ℂ) f).integrable).symm

/-- Extend an automorphism of a dense domain which preserves the ambient norm. -/
private theorem extend_unitary {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [AddCommGroup S] [Module ℂ S]
    (i : S →ₗ[ℂ] E) (hi : Function.Injective i) (hd : DenseRange i)
    (T : S ≃ₗ[ℂ] S) (hn : ∀ x, ‖i (T x)‖ = ‖i x‖) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ x, U (i x) = i (T x) := by
  let D := LinearMap.range i
  let e : S ≃ₗ[ℂ] D := LinearEquiv.ofInjective i hi
  let A := (i.comp T.toLinearMap).comp e.symm.toLinearMap
  have ha (x : S) : A (e x) = i (T x) := by simp [A]
  let B : D →ₗᵢ[ℂ] E := { A with
    norm_map' := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [ha, hn]
      rfl }
  have hd' : DenseRange D.subtypeL := by
    change Dense (Set.range (⇑D.subtype))
    rw [← LinearMap.range_coe, D.range_subtype]
    exact hd
  have hu : IsUniformInducing D.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  let C := B.toContinuousLinearMap.extend D.subtypeL hd' hu
  have hc (x : S) : C (i x) = i (T x) := by
    change C (D.subtypeL (e x)) = _
    unfold C
    rw [ContinuousLinearMap.extend_eq]
    exact ha x
  let F : E →ₗᵢ[ℂ] E := { C.toLinearMap with
    norm_map' := by
      intro y
      change ‖C y‖ = ‖y‖
      refine hd.induction_on y (isClosed_eq C.continuous.norm continuous_norm) (fun x ↦ ?_)
      rw [hc, hn] }
  have hs : Function.Surjective F := by
    intro y
    change y ∈ Set.range F
    refine hd.induction_on y F.isometry.isClosedEmbedding.isClosed_range fun x ↦ ?_
    obtain ⟨z, rfl⟩ := T.surjective x
    exact ⟨i z, hc z⟩
  exact ⟨LinearIsometryEquiv.ofSurjective F hs, hc⟩

private theorem exists_fourier : ∃ F : L² ≃ₗᵢ[ℂ] L², ∀ f : 𝓢(V, ℂ),
    F (f.toLp 2 volume) = ((SchwartzMap.fourierTransformCLE ℂ) f).toLp 2 volume :=
  extend_unitary (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)).toLinearMap
    (SchwartzMap.injective_toLp 2 volume) dense_schwartz
    (SchwartzMap.fourierTransformCLE ℂ).toLinearEquiv norm_fourier_schwartz

/-- Euclidean `L²` Fourier transform with Mathlib's sign and Haar normalization. -/
def fourier : L² ≃ₗᵢ[ℂ] L² := exists_fourier.choose

/-- The `L²` transform extends the ordinary integral on Schwartz functions. -/
theorem fourier_schwartz (f : 𝓢(V, ℂ)) :
    fourier (f.toLp 2 volume) = ((SchwartzMap.fourierTransformCLE ℂ) f).toLp 2 volume :=
  exists_fourier.choose_spec f

end
end SedenionicHopf.OuterProjectionFourier
