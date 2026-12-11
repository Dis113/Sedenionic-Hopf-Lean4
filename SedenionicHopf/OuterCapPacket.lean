import SedenionicHopf.OuterCapProjection
import SedenionicHopf.OuterTail

/-!
# The weighted correction estimate for arbitrary square-integrable packets

Essential support on the cap provides an integrable representative of
the spectrum. Inversion identifies the continuous packet with the given
Hilbert-space element almost everywhere. The positive tube average is
independent of that choice of representative at every point.
-/

namespace SedenionicHopf.OuterCapPacket

open MeasureTheory Filter EuclideanWirtinger Packet OuterProjection OuterProjectionFourier
  OuterProjectionIntegral OuterWindow OuterTail
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterProjectionConj.reflect OuterProjectionConj.reflect_ae from SedenionicHopf.OuterProjectionConj

/-- Compatibility of the inverse Hilbert-space transform with the inverse
Fourier integral on the intersection of the two spaces. -/
theorem inverse_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : Lp ℂ 2 (volume : Measure V)} (hf : Integrable f) :
    ⇑(fourier.symm f) =ᵐ[volume] 𝓕⁻ (f : V → ℂ) := by
  have he : fourier.symm f = OuterProjectionConj.reflect (fourier f) := by
    refine dense_schwartz.induction_on f
      (isClosed_eq fourier.symm.continuous
        (OuterProjectionConj.reflect.continuous.comp fourier.continuous)) ?_
    intro a
    let T : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) := SchwartzMap.fourierTransformCLE ℂ
    have hi : fourier.symm (a.toLp 2 volume) = (T.symm a).toLp 2 volume := by
      apply fourier.injective
      rw [fourier.apply_symm_apply, fourier_schwartz]
      exact congrArg (fun u : 𝓢(V, ℂ) => u.toLp 2 volume) (T.apply_symm_apply a).symm
    rw [hi, fourier_schwartz]
    apply Lp.ext
    have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
    filter_upwards [(T.symm a).coeFn_toLp 2 volume,
      OuterProjectionConj.reflect_ae ((T a).toLp 2 volume),
      hn.ae_eq ((T a).coeFn_toLp 2 volume)] with x hx hy hz
    exact hx.trans (hy.trans hz).symm
  rw [he]
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  filter_upwards [OuterProjectionConj.reflect_ae (fourier f), hn.ae_eq (fourier_integrable_ae f hf)]
    with x hx hy
  exact (hx.trans hy).trans (Real.fourierIntegralInv_eq_fourierIntegral_neg _ x).symm

local notation "L²" => Lp ℂ 2 (volume : Measure (Source 1))

variable {M R r : ℝ} {θ : Source 1}

/-- Recover a continuous inverse transform with actual pointwise cap support. -/
theorem representative (hM : 0 ≤ M) (hR : 1 ≤ R) (hθ : ‖θ‖ = 1)
    {a : L²} (hs : ∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r M θ) :
    ∃ f : Source 1 → ℂ, Integrable f ∧ (∀ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) ∧
      ⇑a =ᵐ[volume] 𝓕⁻ f := by
  obtain ⟨_,_,hm⟩ := OuterCapKernel.exists_multiplier hM
  obtain ⟨m,hc,ht,hu,_⟩ := hm hR r θ hθ
  have hj : MemLp m 2 volume := hc.memLp_of_hasCompactSupport ht
  have hi : Integrable (fourier a) := by
    refine (hj.integrable_mul (Lp.memLp (fourier a))).congr ?_
    filter_upwards [hs] with ξ hξ
    rw [Pi.mul_apply]
    by_cases h : fourier a ξ = 0
    · simp only [h, mul_zero]
    · rw [hu ξ (hξ h), one_mul]
  classical
  let f := (cap R r M θ).indicator (fourier a)
  have he : ⇑(fourier a) =ᵐ[volume] f := by
    filter_upwards [hs] with ξ hξ
    by_cases h : ξ ∈ cap R r M θ
    · exact (Set.indicator_of_mem h _).symm
    · exact (not_ne_iff.mp (mt hξ h)).trans (Set.indicator_of_not_mem h _).symm
  refine ⟨f, hi.congr he, fun ξ h => Set.mem_of_indicator_ne_zero h, ?_⟩
  have hv := inverse_ae hi
  rw [fourier.symm_apply_apply] at hv
  filter_upwards [hv] with x hx
  rw [hx, Real.fourierIntegralInv_eq, Real.fourierIntegralInv_eq]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [hξ]

/-- The one-packet angular correction estimate for essential Fourier support
and the positive half-plane projection on the whole complex Hilbert space. -/
theorem weighted {M L : ℝ} (hM : 0 ≤ M) {χ : Source 1 → ℝ}
    (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ a : L², (∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ (y : Source 1) (g : L²) (H : Source 1 → ℝ),
      let B := tubeEnergy R a θ
      (∀ᵐ x, g x = (H x : ℂ)) →
      Integrable (fun x => bracket R y x ^ 12 * B x * H x ^ 2) →
      Integrable (fun x => χ (scaled R y x)^2 * ‖a x‖^2 * ‖project θ g x‖^2) ∧
      (∫ x, χ (scaled R y x)^2 * ‖a x‖^2 * ‖project θ g x‖^2) ≤
        C * ∫ x, bracket R y x ^ 12 * B x * H x ^ 2 := by
  obtain ⟨C,hC,hb⟩ := OuterCapProjection.weighted hM hm hχ
  refine ⟨C,hC,?_⟩
  intro R hR r θ hθ a ha y g H B hg hi
  obtain ⟨f,hf,hs,he⟩ := representative hM hR hθ ha
  have hv : PacketConvolution.conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2) = B := by
    funext x
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hu := hb hR r θ hθ f hf hs y g H
  dsimp only at hu
  rw [hv] at hu
  obtain ⟨hj,hk⟩ := hu hg hi
  have ht : (fun x => χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2 * ‖project θ g x‖^2) =ᵐ[volume]
      (fun x => χ (scaled R y x)^2 * ‖a x‖^2 * ‖project θ g x‖^2) := by
    filter_upwards [he] with x hx
    rw [hx]
  exact ⟨hj.congr ht, (integral_congr_ae ht.symm).trans_le hk⟩

end
end SedenionicHopf.OuterCapPacket
