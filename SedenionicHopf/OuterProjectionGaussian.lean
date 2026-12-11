import SedenionicHopf.OuterProjectionLimit
import SedenionicHopf.GaussianFourierTest

/-!
# Gaussian regularization of one-sided Fourier data

Use the spectral multiplier `exp (-b ‖ξ‖²)`. Its inverse-transform kernel
is positive. Pairing a modulated multiplier with the Fourier data verifies
positivity of the real part for general `L²` inputs.
-/

namespace SedenionicHopf.OuterProjectionGaussian

noncomputable section
open MeasureTheory Filter OuterProjectionFourier OuterProjectionIntegral
  OuterProjectionSupport OuterProjectionLimit OuterCapModulation GaussianFourierTest
open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap Topology Real
open private OuterProjectionConj.reflect OuterProjectionConj.reflect_ae from
  SedenionicHopf.OuterProjectionConj

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- Reflection exchanges the inverse and forward `L²` transforms. -/
theorem inverse_ae (f : L²) : ∀ᵐ x : V, fourier.symm f x = fourier f (-x) := by
  let R : L² →ₗᵢ[ℝ] L² := OuterProjectionConj.reflect
  have he : fourier.symm f = R (fourier f) := by
    refine dense_schwartz.induction_on f
      (isClosed_eq fourier.symm.continuous (R.continuous.comp fourier.continuous)) ?_
    intro t
    let T : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) := SchwartzMap.fourierTransformCLE ℂ
    have hi : fourier.symm (t.toLp 2 volume) = (T.symm t).toLp 2 volume := by
      apply fourier.injective
      rw [fourier.apply_symm_apply, fourier_schwartz]
      exact congrArg (fun a : 𝓢(V, ℂ) ↦ a.toLp 2 volume) (T.apply_symm_apply t).symm
    rw [hi, fourier_schwartz]
    have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [(T.symm t).coeFn_toLp 2 volume,
      OuterProjectionConj.reflect_ae ((T t).toLp 2 volume),
      hn.ae_eq ((T t).coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ (h₂.trans h₃).symm)
    unfold T
    rw [SchwartzMap.fourierTransformCLE_symm_apply, Real.fourierIntegralInv_eq_fourierIntegral_neg]
    rfl
  rw [he]
  exact OuterProjectionConj.reflect_ae _

private def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private def kernel (n : ℕ) (ξ : V) : ℂ := gaussian (scale n) ξ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem bound (n : ℕ) (ξ : V) : ‖kernel n ξ‖ ≤ 1 := by
  rw [kernel, norm_gaussian, Complex.ofReal_re, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scale_pos n).le) (sq_nonneg _)

private theorem kernel_integrable (n : ℕ) : Integrable (kernel n : V → ℂ) :=
  integrable_gaussian (b := (scale n : ℂ)) (scale_pos n)

private theorem kernel_mem (n : ℕ) : MemLp (kernel n : V → ℂ) 2 volume := by
  have h := kernel_integrable (V := V) n
  apply (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
  refine h.norm.mono' (h.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (bound n ξ)

private theorem kernel_positive (n : ℕ) (x : V) :
    ∃ c : ℝ, 0 ≤ c ∧ 𝓕 (kernel n : V → ℂ) x = (c : ℂ) := by
  have hb := scale_pos n
  refine ⟨(π / scale n) ^ (Module.finrank ℝ V / 2 : ℝ) *
    Real.exp (-π ^ 2 * ‖x‖ ^ 2 / scale n), by positivity, ?_⟩
  have h := fourierIntegral_gaussian_innerProductSpace (V := V) (b := (scale n : ℂ)) hb x
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
  push_cast
  exact h

private theorem filtered_mem (n : ℕ) (f : L²) :
    MemLp (fun ξ ↦ kernel n ξ * fourier f ξ) 2 volume := by
  refine (Lp.memLp (fourier f)).of_le
    ((kernel_integrable n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with ξ
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bound n ξ)

private def filtered (n : ℕ) (f : L²) : L² := (filtered_mem n f).toLp _

private theorem filtered_ae (n : ℕ) (f : L²) :
    ∀ᵐ ξ, filtered n f ξ = kernel n ξ * fourier f ξ := (filtered_mem n f).coeFn_toLp

private theorem filtered_integrable (n : ℕ) (f : L²) : Integrable (filtered n f) :=
  ((kernel_mem n).integrable_mul (Lp.memLp (fourier f))).congr (EventuallyEq.symm (filtered_ae n f))

/-- Gaussian smoothing at scale tending to zero. -/
def smooth (n : ℕ) (f : L²) : L² := fourier.symm (filtered n f)

theorem smooth_support {θ : V} {a : ℝ} {f : L²} (hf : Supported θ a f) (n : ℕ) :
    Supported θ a (smooth n f) := by
  unfold Supported smooth
  rw [fourier.apply_symm_apply]
  filter_upwards [hf, filtered_ae n f] with ξ h₁ h₂ hξ
  rw [h₂, h₁ hξ, mul_zero]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem kernel_limit (ξ : V) : Tendsto (fun n ↦ kernel n ξ) atTop (𝓝 1) := by
  have ht : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ht.neg.mul_const (‖ξ‖ ^ 2)).rexp
  simp only [kernel, gaussian_real]
  simpa only [Function.comp_def, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] using hc

theorem smooth_limit (f : L²) : Tendsto (fun n ↦ smooth n f) atTop (𝓝 f) := by
  have ht : Tendsto (fun n ↦ filtered n f) atTop (𝓝 (fourier f)) := by
    apply dominated (Lp.memLp (fourier f)).norm
    · intro n
      filter_upwards [filtered_ae n f] with ξ hξ
      rw [hξ, ← sub_one_mul, norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [kernel, gaussian_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h : Real.exp (-scale n * ‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scale_pos n).le) (sq_nonneg _))
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [Real.exp_pos (-scale n * ‖ξ‖ ^ 2)]
    · filter_upwards [ae_all_iff.mpr (fun n ↦ filtered_ae n f)] with ξ hξ
      simp only [hξ]
      simpa only [one_mul] using (kernel_limit ξ).mul_const (fourier f ξ)
  simpa only [smooth, Function.comp_def, fourier.symm_apply_apply] using
    (fourier.symm.continuous.tendsto (fourier f)).comp ht

private theorem smooth_ae (n : ℕ) (f : L²) :
    ∀ᵐ x : V, smooth n f x = 𝓕 (filtered n f : V → ℂ) (-x) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  filter_upwards [inverse_ae (filtered n f),
    hn.ae_eq (fourier_integrable_ae _ (filtered_integrable n f))] with x h₁ h₂
  exact h₁.trans h₂

theorem smooth_bounded (n : ℕ) (f : L²) : ∃ C : ℝ, ∀ᵐ x, ‖smooth n f x‖ ≤ C := by
  refine ⟨∫ ξ, ‖filtered n f ξ‖, ?_⟩
  filter_upwards [smooth_ae n f] with x hx
  rw [hx]
  exact FourierPositive.norm_transform_le volume _ _
private theorem kernel_fourier_ae (n : ℕ) :
    ∀ᵐ ξ : V, ∃ c : ℝ, 0 ≤ c ∧ fourier ((kernel_mem n).toLp _) ξ = (c : ℂ) := by
  let k : L² := (kernel_mem n).toLp _
  have hk : ⇑k =ᵐ[volume] kernel n := (kernel_mem n).coeFn_toLp
  have hi : Integrable k := (kernel_integrable n).congr hk.symm
  filter_upwards [fourier_integrable_ae k hi] with ξ hξ
  obtain ⟨c, hc, he⟩ := kernel_positive n ξ
  refine ⟨c, hc, hξ.trans (Eq.trans ?_ he)⟩
  rw [← FourierPositive.transform_volume, ← FourierPositive.transform_volume,
    FourierPositive.transform_eq, FourierPositive.transform_eq]
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  rw [hx]

/-- The regularized function retains a nonnegative real part. -/
theorem smooth_nonneg (n : ℕ) {f : L²} (hf : ∀ᵐ x, 0 ≤ (f x).re) :
    ∀ᵐ x, 0 ≤ (smooth n f x).re := by
  let k : L² := (kernel_mem n).toLp _
  have hk : ⇑k =ᵐ[volume] kernel n := (kernel_mem n).coeFn_toLp
  filter_upwards [smooth_ae n f] with x hx
  let t := modulate (-x) k
  have h : smooth n f x = (inner t (fourier f) : ℂ) := by
    rw [hx, ← FourierPositive.transform_volume, FourierPositive.transform_eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [filtered_ae n f, modulate_ae (-x) k, hk] with ξ h₁ h₂ h₃
    unfold t
    rw [RCLike.inner_apply', h₁, h₂, h₃, map_mul, kernel, gaussian_real,
      Complex.conj_ofReal, mul_assoc]
  rw [h, ← fourier.symm.inner_map_map, fourier.symm_apply_apply, L2.inner_def]
  change 0 ≤ RCLike.re (∫ y, (inner (fourier.symm t y) (f y) : ℂ))
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_nonneg_of_ae
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  have hs := (measurePreserving_sub_right (volume : Measure V) (-x)).quasiMeasurePreserving
  filter_upwards [inverse_ae t, hn.ae (fourier_modulate_ae (-x) k),
    hn.ae (hs.ae (kernel_fourier_ae n)), hf] with y h₁ h₂ h₃ h₄
  obtain ⟨c, hc, he⟩ := h₃
  change fourier k _ = _ at he
  change 0 ≤ (inner (fourier.symm t y) (f y) : ℂ).re
  rw [h₁, show t = modulate (-x) k from rfl, h₂, he, RCLike.inner_apply',
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hc h₄

end
end SedenionicHopf.OuterProjectionGaussian
