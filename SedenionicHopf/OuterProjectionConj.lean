import SedenionicHopf.OuterProjectionFourier

/-!
# Conjugation symmetry of the Euclidean `L²` transform

First commute the Fourier integral with complex conjugation on Schwartz maps,
then pass to the `L²` completion before taking almost-everywhere representatives.
-/

namespace SedenionicHopf.OuterProjectionConj

noncomputable section
open MeasureTheory Filter OuterProjectionFourier
open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- Pointwise complex conjugation on `L²`, viewed as a real-linear map. -/
def conjugate : L² →L[ℝ] L² := Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

theorem conjugate_ae (f : L²) : ∀ᵐ x, conjugate f x = conj (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f

private def reflect : L² →ₗᵢ[ℝ] L² :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Measure.measurePreserving_neg volume)

private theorem reflect_ae (f : L²) : ∀ᵐ ξ : V, reflect f ξ = f (-ξ) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private def conjSchwartz (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) where
  toFun := Complex.conjLIE ∘ f
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, fun x ↦ ?_⟩
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hC x

private theorem fourier_conjugate_schwartz (f : 𝓢(V, ℂ)) :
    fourier (conjugate (f.toLp 2 volume)) = conjugate (reflect (fourier (f.toLp 2 volume))) := by
  have he : conjugate (f.toLp 2 volume) = (conjSchwartz f).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [conjugate_ae (f.toLp 2 volume), f.coeFn_toLp 2 volume,
      (conjSchwartz f).coeFn_toLp 2 volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [he, fourier_schwartz, fourier_schwartz]
  let g := SchwartzMap.fourierTransformCLE ℂ f
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [(SchwartzMap.fourierTransformCLE ℂ (conjSchwartz f)).coeFn_toLp 2 volume,
    conjugate_ae (reflect (g.toLp 2 volume)), reflect_ae (g.toLp 2 volume),
    hn.ae_eq (g.coeFn_toLp 2 volume)] with ξ h₁ h₂ h₃ h₄
  change g.toLp 2 volume (-ξ) = g (-ξ) at h₄
  change _ = conjugate (reflect (g.toLp 2 volume)) ξ
  rw [h₁, h₂, h₃, h₄]
  change FourierPositive.transform volume (fun x ↦ conj (f x)) ξ =
    conj (FourierPositive.transform volume f (-ξ))
  rw [← FourierPositive.transform_neg_conj]
  simp only [FourierPositive.transform, VectorFourier.fourierIntegral,
    LinearMap.neg_apply, innerₗ_apply, inner_neg_right, neg_neg]

/-- Conjugating in space reflects and conjugates the Fourier transform. -/
theorem fourier_conjugate_ae (f : L²) :
    ∀ᵐ ξ : V, fourier (conjugate f) ξ = conj (fourier f (-ξ)) := by
  have he : fourier (conjugate f) = conjugate (reflect (fourier f)) := by
    refine dense_schwartz.induction_on f ?_ fourier_conjugate_schwartz
    exact isClosed_eq (fourier.continuous.comp conjugate.continuous)
      (conjugate.continuous.comp (reflect.continuous.comp fourier.continuous))
  rw [he]
  filter_upwards [conjugate_ae (reflect (fourier f)), reflect_ae (fourier f)] with ξ h₁ h₂
  rw [h₁, h₂]

end
end SedenionicHopf.OuterProjectionConj
