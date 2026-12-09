import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Gaussian integration with a mixed real and imaginary linear source

All integrals below use the Euclidean Lebesgue measure. The mixed-source
formula is derived from Mathlib's Gaussian integral with an arbitrary vector
of complex coefficients, using orthonormal coordinates. No Fourier or
contour-translation identity is assumed.
-/

namespace SedenionicHopf.GaussianLinearSource

open MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A Gaussian with independent real and imaginary linear sources. -/
noncomputable def kernel (lam : ℝ) (A C x : V) : ℂ :=
  Complex.exp (-((Real.pi * lam : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
    (Real.pi : ℂ) * (⟪x, A⟫ : ℂ) + (Real.pi : ℂ) * Complex.I * (⟪x, C⟫ : ℂ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_kernel (lam : ℝ) (A C : V) : Continuous (kernel lam A C) := by
  unfold kernel
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_kernel (lam : ℝ) (A C x : V) :
    ‖kernel lam A C x‖ = Real.exp (-(Real.pi * lam) * ‖x‖ ^ 2 + Real.pi * ⟪x, A⟫) := by
  rw [kernel, Complex.norm_exp]
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero]

private theorem euclidean_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    (‖x‖ : ℂ) ^ 2 = ∑ i, (x i : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem euclidean_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    (⟪x, y⟫ : ℂ) = ∑ i, (x i : ℂ) * (y i : ℂ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem euclidean_kernel_coordinates {ι : Type*} [Fintype ι]
    (lam : ℝ) (A C : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    kernel lam A C ((EuclideanSpace.measurableEquiv ι).symm x) =
      Complex.exp (-((Real.pi * lam : ℝ) : ℂ) * ∑ i, (x i : ℂ) ^ 2 +
        ∑ i, ((Real.pi : ℂ) * (A i : ℂ) +
          (Real.pi : ℂ) * Complex.I * (C i : ℂ)) * (x i : ℂ)) := by
  rw [kernel, euclidean_norm_sq, euclidean_inner, euclidean_inner]
  congr 1
  simp only [EuclideanSpace.measurableEquiv, MeasurableEquiv.symm_mk,
    MeasurableEquiv.coe_mk, WithLp.equiv_symm_pi_apply]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_assoc]
  congr 1
  funext i
  ring

private theorem source_squares {ι : Type*} [Fintype ι]
    (A C : EuclideanSpace ℝ ι) :
    (∑ i, ((Real.pi : ℂ) * (A i : ℂ) +
      (Real.pi : ℂ) * Complex.I * (C i : ℂ)) ^ 2) =
      (Real.pi : ℂ) ^ 2 *
        ((‖A‖ : ℂ) ^ 2 - (‖C‖ : ℂ) ^ 2 + 2 * Complex.I * (⟪A, C⟫ : ℂ)) := by
  rw [euclidean_norm_sq, euclidean_norm_sq, euclidean_inner]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem integrable_kernel_euclidean {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) (A C : EuclideanSpace ℝ ι) :
    Integrable (kernel lam A C) := by
  have hmp := (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simpa only [Function.comp_def, euclidean_kernel_coordinates] using
    GaussianFourier.integrable_cexp_neg_mul_sum_add
      (show 0 < ((Real.pi * lam : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos hlam)
      (fun i => (Real.pi : ℂ) * (A i : ℂ) + (Real.pi : ℂ) * Complex.I * (C i : ℂ))

private theorem integral_kernel_euclidean {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) (A C : EuclideanSpace ℝ ι) :
    (∫ x, kernel lam A C x) =
      (Real.pi / ((Real.pi * lam : ℝ) : ℂ)) ^ (Fintype.card ι / 2 : ℂ) *
        Complex.exp (((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖A‖ : ℂ) ^ 2 - (‖C‖ : ℂ) ^ 2 + 2 * Complex.I * (⟪A, C⟫ : ℂ))) := by
  have hmp := (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp only [Function.comp_def, euclidean_kernel_coordinates]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add
    (show 0 < ((Real.pi * lam : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos hlam),
    source_squares]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero, hlam.ne']
  ring

/-- Absolute integrability for every mixed real/imaginary source. -/
theorem integrable_kernel {lam : ℝ} (hlam : 0 < lam) (A C : V) :
    Integrable (kernel lam A C) := by
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  rw [← e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding]
  convert integrable_kernel_euclidean hlam (e.symm A) (e.symm C) using 1
  funext x
  simp only [Function.comp_apply, kernel, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_eq_flip]

/-- The exact Gaussian integral, in arbitrary finite real dimension. -/
theorem integral_kernel {lam : ℝ} (hlam : 0 < lam) (A C : V) :
    (∫ x, kernel lam A C x) =
      ((lam ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖A‖ : ℂ) ^ 2 - (‖C‖ : ℂ) ^ 2 + 2 * Complex.I * (⟪A, C⟫ : ℂ))) := by
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  have he : (fun x => kernel lam A C (e x)) = kernel lam (e.symm A) (e.symm C) := by
    funext x
    simp only [kernel, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_eq_flip]
  rw [he, integral_kernel_euclidean hlam]
  simp only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map,
    Fintype.card_fin]
  congr 1
  have hbase : (Real.pi : ℂ) / ((Real.pi * lam : ℝ) : ℂ) = ((lam⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero, hlam.ne']
  have hexp : (Module.finrank ℝ V / 2 : ℂ) =
      (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hbase, hexp, ← Complex.ofReal_cpow (inv_nonneg.mpr hlam.le)]
  congr 1
  rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  congr 1
  ring

/-- The integral in real dimension `2*n`, without any fractional power. -/
theorem integral_kernel_even (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {lam : ℝ} (hlam : 0 < lam) (A C : V) :
    (∫ x, kernel lam A C x) =
      (((lam ^ n)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖A‖ : ℂ) ^ 2 - (‖C‖ : ℂ) ^ 2 + 2 * Complex.I * (⟪A, C⟫ : ℂ))) := by
  rw [integral_kernel hlam]
  congr 2
  have hexp : -(Module.finrank ℝ V : ℝ) / 2 = -(n : ℝ) := by rw [hdim]; push_cast; ring
  rw [hexp, Real.rpow_neg hlam.le, Real.rpow_natCast]

/-- Completing the square leaves half of the negative quadratic term. -/
theorem quadratic_completion {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    -a * t ^ 2 + b * t ≤ -(a / 2) * t ^ 2 + b ^ 2 / (2 * a) := by
  have h : b * t - (a / 2) * t ^ 2 ≤ b ^ 2 / (2 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).2
    nlinarith [sq_nonneg (a * t - b)]
  linarith

/-- A quantitative Gaussian majorant, valid also for negative linear coefficients. -/
theorem exp_neg_sq_add_le {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    Real.exp (-a * t ^ 2 + b * t) ≤
      Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [add_comm] using quadratic_completion ha b t

/-- A Gaussian dominates arbitrary real exponential growth in the norm. -/
theorem integrable_exp_neg_sq_add_norm {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2 + b * ‖x‖)) := by
  have hg : Integrable (fun x : V => Real.exp (-(a / 2) * ‖x‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := V) (b := ((a / 2 : ℝ) : ℂ))
      (by simpa using half_pos ha) 0 (0 : V)).norm
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h
  apply (hg.const_mul (Real.exp (b ^ 2 / (2 * a)))).mono'
    (by exact (show Continuous (fun x : V => Real.exp (-a * ‖x‖ ^ 2 + b * ‖x‖))
      from by fun_prop).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_sq_add_le ha b ‖x‖

end SedenionicHopf.GaussianLinearSource
