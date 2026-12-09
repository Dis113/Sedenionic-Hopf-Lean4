import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier-positive kernels

Fourier positivity below is a condition on Mathlib's actual Fourier integral
with the kernel `exp (-2πi⟪x, ξ⟫)`.  Fourier inversion supplies the boundedness
and positive-kernel consequences; they are not included as assumptions.
-/

namespace SedenionicHopf.FourierPositive

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Nonnegativity of the literal complex Fourier integral. -/
def HasNonnegativeFourier (a : SchwartzMap V ℂ) : Prop :=
  ∀ ξ, (𝓕 a ξ).im = 0 ∧ 0 ≤ (𝓕 a ξ).re

theorem fourier_integrable (a : SchwartzMap V ℂ) : Integrable (𝓕 a) :=
  (SchwartzMap.fourierTransformCLM ℂ a).integrable

theorem fourier_eq_ofReal {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (ξ : V) : 𝓕 a ξ = ((𝓕 a ξ).re : ℂ) := by
  apply Complex.ext <;> simp [ha ξ]

theorem norm_fourier_eq_re {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (ξ : V) : ‖𝓕 a ξ‖ = (𝓕 a ξ).re := by
  rw [fourier_eq_ofReal ha ξ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ha ξ).2]
  rfl

theorem integral_fourier (a : SchwartzMap V ℂ) : (∫ ξ, 𝓕 a ξ) = a 0 := by
  have h := a.integrable.fourier_inversion (fourier_integrable a)
    (a.continuous.continuousAt (x := 0))
  simpa [Real.fourierIntegralInv_eq] using h

theorem norm_le_origin {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (x : V) : ‖a x‖ ≤ (a 0).re := by
  have hi := a.integrable.fourier_inversion (fourier_integrable a)
    (a.continuous.continuousAt (x := x))
  rw [← hi, Real.fourierIntegralInv_eq]
  calc
    ‖∫ ξ, Real.fourierChar ⟪ξ, x⟫ • 𝓕 a ξ‖
        ≤ ∫ ξ, ‖Real.fourierChar ⟪ξ, x⟫ • 𝓕 a ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ, (𝓕 a ξ).re := by simp_rw [Circle.norm_smul, norm_fourier_eq_re ha]
    _ = (a 0).re := (integral_re (fourier_integrable a)).trans
      (congrArg Complex.re (integral_fourier a))

theorem origin_nonneg {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a) :
    0 ≤ (a 0).re := (norm_nonneg _).trans (norm_le_origin ha 0)

theorem origin_pos {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (h0 : 0 < (𝓕 a 0).re) : 0 < (a 0).re := by
  by_contra h
  have hz : (a 0).re = 0 := le_antisymm (not_lt.mp h) (origin_nonneg ha)
  have ha0 : (a : V → ℂ) = fun _ => 0 := by
    funext x
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [hz] using norm_le_origin ha x) (norm_nonneg _)
  simp only [ha0, Real.fourierIntegral_eq, smul_zero, integral_zero, Complex.zero_re,
    lt_self_iff_false] at h0

/-- The unit complex phase appearing in Fourier inversion. -/
noncomputable def phase (x ξ : V) : ℂ := Real.fourierChar ⟪x, ξ⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem norm_phase (x ξ : V) : ‖phase x ξ‖ = 1 := Circle.norm_coe _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_phase : Continuous (fun p : V × V => phase p.1 p.2) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_inner)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_sub (x y ξ : V) : phase (x - y) ξ = phase x ξ * conj (phase y ξ) := by
  simp only [phase, sub_eq_add_neg, inner_add_left, inner_neg_left,
    Real.fourierChar.map_add_eq_mul, Circle.coe_mul, Circle.starRingEnd_addChar]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_symm (x ξ : V) : phase x ξ = phase ξ x := by rw [phase, phase, real_inner_comm]

/-- Fourier integral with an arbitrary spatial measure and the usual negative sign. -/
noncomputable def transform (μ : Measure V) (f : V → ℂ) : V → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ V) f

@[simp] theorem transform_volume (f : V → ℂ) : transform volume f = 𝓕 f := rfl

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem transform_eq (μ : Measure V) (f : V → ℂ) (ξ : V) :
    transform μ f ξ = ∫ x, conj (phase x ξ) * f x ∂μ := by
  simp only [transform, VectorFourier.fourierIntegral, phase,
    Circle.starRingEnd_addChar, innerₗ_apply, Circle.smul_def, smul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem continuous_transform {μ : Measure V} {f : V → ℂ} (hf : Integrable f μ) :
    Continuous (transform μ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem norm_transform_le (μ : Measure V) (f : V → ℂ) (ξ : V) :
    ‖transform μ f ξ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem inversion (a : SchwartzMap V ℂ) (x : V) :
    a x = ∫ ξ, phase x ξ * 𝓕 a ξ := by
  have h := a.integrable.fourier_inversion (fourier_integrable a)
    (a.continuous.continuousAt (x := x))
  simpa only [Real.fourierIntegralInv_eq, Circle.smul_def, smul_eq_mul,
    phase, real_inner_comm] using h.symm

theorem integrable_phase_mul (x : V) {g : V → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => phase x ξ * g ξ) := by
  apply hg.norm.mono'
    (((continuous_phase.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ξ => by simp)

theorem fourier_modulate (a : SchwartzMap V ℂ) (x y : V) :
    𝓕 (fun ξ => phase x ξ * 𝓕 a ξ) y = a (x - y) := by
  rw [← transform_volume, transform_eq, inversion a (x - y)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [phase_sub, phase_symm ξ y]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem inner_flip : (innerₗ V).flip = innerₗ V := by
  ext x y
  exact real_inner_comm x y

theorem convolution_eq (a : SchwartzMap V ℂ) {μ : Measure V} [SigmaFinite μ]
    {f : V → ℂ} (hf : Integrable f μ) (x : V) :
    (∫ y, a (x - y) * f y ∂μ) =
      ∫ ξ, phase x ξ * 𝓕 a ξ * transform μ f ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := volume) (ν := μ) (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner
    (integrable_phase_mul x (fourier_integrable a)) hf
  rw [inner_flip] at h
  change (∫ y, 𝓕 (fun ξ => phase x ξ * 𝓕 a ξ) y * f y ∂μ) =
    ∫ ξ, phase x ξ * 𝓕 a ξ * transform μ f ξ at h
  simpa only [fourier_modulate] using h

theorem integrable_weighted_transform (a : SchwartzMap V ℂ) {μ : Measure V}
    {f : V → ℂ} (hf : Integrable f μ) :
    Integrable (fun ξ => 𝓕 a ξ * transform μ f ξ) := by
  apply ((fourier_integrable a).norm.mul_const (∫ x, ‖f x‖ ∂μ)).mono'
    ((fourier_integrable a).aestronglyMeasurable.mul
      (continuous_transform hf).aestronglyMeasurable)
  filter_upwards with ξ
  change ‖𝓕 a ξ * transform μ f ξ‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_transform_le μ f ξ) (norm_nonneg _)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem transform_neg_conj (μ : Measure V) (f : V → ℂ) (ξ : V) :
    VectorFourier.fourierIntegral Real.fourierChar μ (-innerₗ V)
      (fun x => conj (f x)) ξ = conj (transform μ f ξ) := by
  rw [transform_eq, ← integral_conj]
  simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply,
    neg_neg, Circle.smul_def, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, map_star, star_star, phase, Complex.conj_conj]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [BorelSpace V] in
private theorem integrable_conjugate {μ : Measure V} {f : V → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ := by
  apply hf.norm.mono'
    (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by simp)

theorem integral_inverse_mul_conj {μ : Measure V} [SigmaFinite μ]
    {f g : V → ℂ} (hf : Integrable f μ) (hg : Integrable g) :
    (∫ x, 𝓕⁻ g x * conj (f x) ∂μ) =
      ∫ ξ, g ξ * conj (transform μ f ξ) := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := volume) (ν := μ) (L := -innerₗ V)
    Real.continuous_fourierChar continuous_inner.neg hg (integrable_conjugate hf)
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply, real_inner_comm]
  rw [hflip] at h
  simpa only [Real.fourierIntegralInv, transform_neg_conj, smul_eq_mul] using h

/-- Absolute integrability of the spatial quadratic form, already for `L¹` fields. -/
theorem quadratic_integrable (a : SchwartzMap V ℂ) {μ : Measure V} [SigmaFinite μ]
    {f : V → ℂ} (hf : Integrable f μ) :
    Integrable (fun p : V × V => a (p.1 - p.2) * f p.2 * conj (f p.1)) (μ.prod μ) := by
  apply ((hf.norm.mul_prod hf.norm).const_mul (SchwartzMap.seminorm ℂ 0 0 a)).mono'
    ((((a.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.snd).mul (integrable_conjugate hf).aestronglyMeasurable.fst)
  filter_upwards with p
  change ‖a (p.1 - p.2) * f p.2 * conj (f p.1)‖ ≤ _
  simp only [norm_mul, RCLike.norm_conj]
  calc
    ‖a (p.1 - p.2)‖ * ‖f p.2‖ * ‖f p.1‖
        ≤ SchwartzMap.seminorm ℂ 0 0 a * ‖f p.2‖ * ‖f p.1‖ := by
          gcongr
          exact a.norm_le_seminorm ℂ _
    _ = SchwartzMap.seminorm ℂ 0 0 a * (‖f p.1‖ * ‖f p.2‖) := by ring

/-- The quadratic-form identity, proved by two applications of Fourier Fubini. -/
theorem quadratic_eq (a : SchwartzMap V ℂ) {μ : Measure V} [SigmaFinite μ]
    {f : V → ℂ} (hf : Integrable f μ) :
    (∫ p : V × V, a (p.1 - p.2) * f p.2 * conj (f p.1) ∂μ.prod μ) =
      ∫ ξ, 𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ) := by
  let g : V → ℂ := fun ξ => 𝓕 a ξ * transform μ f ξ
  have hg : Integrable g := integrable_weighted_transform a hf
  have hconv (x : V) : (∫ y, a (x - y) * f y ∂μ) = 𝓕⁻ g x := by
    rw [convolution_eq a hf, Real.fourierIntegralInv_eq]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [Circle.smul_def, smul_eq_mul, g, phase, real_inner_comm]
    ring
  rw [integral_prod _ (quadratic_integrable a hf)]
  simp_rw [integral_mul_const, hconv]
  rw [integral_inverse_mul_conj hf hg]
  apply integral_congr_ae
  filter_upwards with ξ
  dsimp only [g]
  rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow]

theorem spectral_quadratic_integrable (a : SchwartzMap V ℂ) {μ : Measure V}
    {f : V → ℂ} (hf : Integrable f μ) :
    Integrable (fun ξ => 𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ)) := by
  apply ((fourier_integrable a).norm.mul_const ((∫ x, ‖f x‖ ∂μ) ^ 2)).mono'
    ((fourier_integrable a).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp ((continuous_transform hf).norm.pow 2)).aestronglyMeasurable))
  filter_upwards with ξ
  change ‖𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (‖transform μ f ξ‖))]
  gcongr
  exact norm_transform_le μ f ξ

/-- A Fourier-positive Schwartz function gives a nonnegative continuum kernel form. -/
theorem quadratic_nonneg {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    {μ : Measure V} [SigmaFinite μ] {f : V → ℂ} (hf : Integrable f μ) :
    0 ≤ (∫ p : V × V, a (p.1 - p.2) * f p.2 * conj (f p.1) ∂μ.prod μ).re := by
  rw [quadratic_eq a hf]
  change 0 ≤ RCLike.re (∫ ξ, 𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ))
  rw [← integral_re (spectral_quadratic_integrable a hf)]
  apply integral_nonneg
  intro ξ
  change 0 ≤ (𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (ha ξ).2 (sq_nonneg _)

theorem abs_re_le_origin {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (x : V) : |(a x).re| ≤ (a 0).re :=
  (Complex.abs_re_le_norm _).trans (norm_le_origin ha x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem real_integrand {a : SchwartzMap V ℂ} (haReal : ∀ x, (a x).im = 0)
    (f : V → ℂ) (p : V × V) :
    (a (p.1 - p.2) * f p.2 * conj (f p.1)).re =
      (a (p.1 - p.2)).re * (f p.2 * conj (f p.1)).re := by
  rw [mul_assoc, Complex.mul_re, haReal, zero_mul, sub_zero]

theorem real_quadratic_integrable {a : SchwartzMap V ℂ}
    (haReal : ∀ x, (a x).im = 0) {μ : Measure V} [SigmaFinite μ]
    {f : V → ℂ} (hf : Integrable f μ) :
    Integrable (fun p : V × V =>
      (a (p.1 - p.2)).re * (f p.2 * conj (f p.1)).re) (μ.prod μ) :=
  (quadratic_integrable a hf).re.congr
    (Filter.Eventually.of_forall (real_integrand haReal f))

/-- The real scalar identity; no Fourier sign assumption is needed. -/
theorem quadratic_eq_real {a : SchwartzMap V ℂ} (haReal : ∀ x, (a x).im = 0)
    {μ : Measure V} [SigmaFinite μ] {f : V → ℂ} (hf : Integrable f μ) :
    (∫ p : V × V, (a (p.1 - p.2)).re * (f p.2 * conj (f p.1)).re ∂μ.prod μ) =
      ∫ ξ, (𝓕 a ξ).re * ‖transform μ f ξ‖ ^ 2 := by
  have h := congrArg RCLike.re (quadratic_eq a hf)
  rw [← integral_re (quadratic_integrable a hf),
    ← integral_re (spectral_quadratic_integrable a hf)] at h
  change (∫ p : V × V, (a (p.1 - p.2) * f p.2 * conj (f p.1)).re ∂μ.prod μ) =
    ∫ ξ, (𝓕 a ξ * ((‖transform μ f ξ‖ ^ 2 : ℝ) : ℂ)).re at h
  simpa only [real_integrand haReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using h

/-- Real-valued kernel form, in the orientation used by matrix-entry integration. -/
theorem quadratic_nonneg_real {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0) {μ : Measure V} [SigmaFinite μ]
    {f : V → ℂ} (hf : Integrable f μ) :
    0 ≤ ∫ p : V × V, (a (p.1 - p.2)).re * (f p.2 * conj (f p.1)).re ∂μ.prod μ := by
  have h := quadratic_nonneg ha hf
  change 0 ≤ RCLike.re (∫ p : V × V,
    a (p.1 - p.2) * f p.2 * conj (f p.1) ∂μ.prod μ) at h
  rw [← integral_re (quadratic_integrable a hf)] at h
  change 0 ≤ ∫ p : V × V, (a (p.1 - p.2) * f p.2 * conj (f p.1)).re ∂μ.prod μ at h
  simpa only [real_integrand haReal] using h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem finite_phase_quadratic {ι : Type*} [Fintype ι] (x : ι → V) (c : ι → ℂ)
    (ξ : V) :
    (∑ i, ∑ j, phase (x i - x j) ξ * c j * conj (c i)) =
      ((‖∑ i, conj (phase (x i) ξ) * c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, phase_sub]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Positive definiteness on arbitrary finite configurations, with complex coefficients. -/
theorem finite_quadratic_nonneg {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a)
    {ι : Type*} [Fintype ι] (x : ι → V) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, a (x i - x j) * c j * conj (c i)).re := by
  let g (i j : ι) (ξ : V) := phase (x i - x j) ξ * 𝓕 a ξ * c j * conj (c i)
  have hg (i j : ι) : Integrable (g i j) :=
    ((integrable_phase_mul (x i - x j) (fourier_integrable a)).mul_const (c j)).mul_const _
  have hsum : Integrable (fun ξ => ∑ i, ∑ j, g i j ξ) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hg i j))
  have hentry (i j : ι) : (∫ ξ, g i j ξ) = a (x i - x j) * c j * conj (c i) := by
    dsimp only [g]
    rw [integral_mul_const, integral_mul_const, ← inversion]
  have hspatial : (∑ i, ∑ j, a (x i - x j) * c j * conj (c i)) =
      ∫ ξ, ∑ i, ∑ j, g i j ξ := by
    rw [integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j _ => hg i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hg i j)]
    simp only [hentry]
  have hspectral (ξ : V) : (∑ i, ∑ j, g i j ξ) =
      𝓕 a ξ * ((‖∑ i, conj (phase (x i) ξ) * c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← finite_phase_quadratic x c ξ]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [g]
    ring
  rw [hspatial]
  change 0 ≤ RCLike.re (∫ ξ, ∑ i, ∑ j, g i j ξ)
  rw [← integral_re hsum]
  apply integral_nonneg
  intro ξ
  change 0 ≤ (∑ i, ∑ j, g i j ξ).re
  rw [hspectral]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (ha ξ).2 (sq_nonneg _)

end SedenionicHopf.FourierPositive
