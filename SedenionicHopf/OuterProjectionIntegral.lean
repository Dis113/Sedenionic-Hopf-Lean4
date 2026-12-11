import SedenionicHopf.OuterProjectionFourier

/-!
# Uniqueness and compatibility with the Fourier integral

Test against smooth compactly supported functions and move the transform
across the pairing by Fubini or by the `L²` isometry.
-/

namespace SedenionicHopf.OuterProjectionIntegral

open MeasureTheory Filter OuterProjectionFourier
open scoped FourierTransform ComplexConjugate SchwartzMap ContDiff
open private OuterProjectionFourier.test from SedenionicHopf.OuterProjectionFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

private theorem pair {φ : V → ℂ} (hi : Integrable φ) (t : 𝓢(V, ℂ)) :
    (∫ x, conj (𝓕⁻ t x) * φ x) = ∫ ξ, conj (t ξ) * 𝓕 φ ξ := by
  have h := congrArg conj (FourierPositive.integral_inverse_mul_conj hi t.integrable)
  simpa only [← integral_conj, map_mul, Complex.conj_conj,
    FourierPositive.transform_volume] using h

/-- Injectivity of the integral Fourier transform on `L¹`, modulo null sets. -/
theorem unique {φ : V → ℂ} (hi : Integrable φ) (hz : ∀ ξ, 𝓕 φ ξ = 0) :
    φ =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
  intro g hd hc
  let t := OuterProjectionFourier.test g hd hc
  let T : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) := SchwartzMap.fourierTransformCLE ℂ
  have h := pair hi (T t)
  have ht : 𝓕⁻ (T t) = (t : V → ℂ) := by
    rw [← SchwartzMap.fourierTransformCLE_symm_apply ℂ]
    exact congrArg (fun u : 𝓢(V, ℂ) ↦ (u : V → ℂ)) (T.symm_apply_apply t)
  rw [ht] at h
  change (∫ x, conj (g x : ℂ) * φ x) = _ at h
  simpa only [hz, mul_zero, integral_zero, Complex.conj_ofReal, Complex.real_smul] using h

/-- The unitary Fourier transform agrees with the ordinary integral on `L¹ ∩ L²`. -/
theorem fourier_integrable_ae (f : L²) (hf : Integrable f) :
    ⇑(fourier f) =ᵐ[volume] 𝓕 (f : V → ℂ) := by
  have hc : Continuous (𝓕 (f : V → ℂ)) := FourierPositive.continuous_transform hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourier f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let t := OuterProjectionFourier.test g hd hg
  let T : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) := SchwartzMap.fourierTransformCLE ℂ
  have ht : fourier ((T.symm t).toLp 2 volume) = t.toLp 2 volume := by
    rw [fourier_schwartz]
    exact congrArg (fun u : 𝓢(V, ℂ) ↦ u.toLp 2 volume) (T.apply_symm_apply t)
  calc
    _ = (inner (t.toLp 2 volume) (fourier f) : ℂ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.coeFn_toLp 2 volume] with ξ h
      rw [h, RCLike.inner_apply']
      change g ξ • fourier f ξ = conj (g ξ : ℂ) * fourier f ξ
      rw [Complex.conj_ofReal, Complex.real_smul]
    _ = (inner ((T.symm t).toLp 2 volume) f : ℂ) := by
      rw [← ht, fourier.inner_map_map]
    _ = ∫ x, conj (𝓕⁻ t x) * f x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(T.symm t).coeFn_toLp 2 volume] with x h
      rw [h, RCLike.inner_apply', ← SchwartzMap.fourierTransformCLE_symm_apply ℂ]
    _ = _ := by
      rw [pair hf t]
      change (∫ ξ, conj (g ξ : ℂ) * 𝓕 (f : V → ℂ) ξ) = _
      simp only [Complex.conj_ofReal, Complex.real_smul]

end SedenionicHopf.OuterProjectionIntegral
