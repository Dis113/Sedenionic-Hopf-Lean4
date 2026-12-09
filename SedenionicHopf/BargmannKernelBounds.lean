import SedenionicHopf.BargmannKernel

/-!
# Spectral Gaussian domination for bounded Bargmann sources

The bounds here are derived from the exact Fourier integral of the pair
kernel. They supply integrable majorants for both the Fourier transform
and the Gaussian-renormalized spectral amplitude in Lemma 20.9.
-/

namespace SedenionicHopf.BargmannKernelBounds

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual spectral Gaussian majorant, with its Euclidean prefactor. -/
def spectralBound (lam T : ℝ) (ξ : V) : ℝ :=
  lam ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (5 * Real.pi * T ^ 2 / lam) *
    Real.exp (-3 * Real.pi * ‖ξ‖ ^ 2 / (4 * lam))

omit [FiniteDimensional ℝ V] in
theorem spectralBound_nonneg {lam : ℝ} (hlam : 0 < lam) (T : ℝ) (ξ : V) :
    0 ≤ spectralBound lam T ξ := by
  unfold spectralBound
  positivity

omit [FiniteDimensional ℝ V] in
private theorem source_difference_bound (cs : ComplexStructure V) {T : ℝ}
    (hT : 0 ≤ T) {u w : V} (hu : ‖u‖ ≤ T) (hw : ‖w‖ ≤ T) (ξ : V) :
    ‖u + w‖ ^ 2 - ‖cs.J (w - u) - (2 : ℝ) • ξ‖ ^ 2 ≤
      20 * T ^ 2 - 3 * ‖ξ‖ ^ 2 := by
  have hA : ‖u + w‖ ≤ 2 * T := by
    calc
      _ ≤ ‖u‖ + ‖w‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hA2 : ‖u + w‖ ^ 2 ≤ (2 * T) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hT)).2 hA
  have hB : ‖cs.J (w - u)‖ ≤ 2 * T := by
    rw [cs.norm_J]
    calc
      _ ≤ ‖w‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hInner : ⟪cs.J (w - u), ξ⟫ ≤ 2 * T * ‖ξ‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg ξ))
  have hNorm : ‖(2 : ℝ) • ξ‖ ^ 2 = 4 * ‖ξ‖ ^ 2 := by
    rw [norm_smul]
    norm_num
    ring
  rw [norm_sub_sq_real, real_inner_smul_right, hNorm]
  nlinarith [sq_nonneg ‖cs.J (w - u)‖, sq_nonneg (4 * T - ‖ξ‖)]

omit [FiniteDimensional ℝ V] in
/-- Multiplication by the renormalizing Gaussian leaves a decaying
Gaussian. This identity is exact, with no asymptotic error. -/
theorem spectralBound_mul_exp_eq {lam : ℝ} (hlam : 0 < lam) (T : ℝ) (ξ : V) :
    spectralBound lam T ξ * Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)) =
      (lam ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (5 * Real.pi * T ^ 2 / lam)) *
        Real.exp (-Real.pi * ‖ξ‖ ^ 2 / (4 * lam)) := by
  simp only [spectralBound, mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  field_simp [hlam.ne']
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- Exact norm of the Fourier integral at zero displacement. -/
theorem norm_fourier_pairKernel_zero (cs : ComplexStructure V) {lam : ℝ}
    (hlam : 0 < lam) (u w ξ : V) :
    ‖𝓕 (BargmannKernel.pairKernel cs lam 0 u w) ξ‖ =
      lam ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        Real.exp ((Real.pi / (4 * lam)) *
          (‖u + w‖ ^ 2 - ‖cs.J (w - u) - (2 : ℝ) • ξ‖ ^ 2)) := by
  rw [BargmannKernel.fourier_pairKernel_zero cs hlam, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlam.le _), Complex.norm_exp]
  congr 1
  congr 1
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, zero_add, add_zero,
    sub_zero, mul_one, one_mul]

/-- The spectral Gaussian estimate for every actual pair of bounded
source points. The constant follows from the literal Fourier formula. -/
theorem norm_fourier_pairKernel_zero_le (cs : ComplexStructure V) {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) {u w : V}
    (hu : ‖u‖ ≤ T) (hw : ‖w‖ ≤ T) (ξ : V) :
    ‖𝓕 (BargmannKernel.pairKernel cs lam 0 u w) ξ‖ ≤ spectralBound lam T ξ := by
  rw [norm_fourier_pairKernel_zero cs hlam]
  calc
    _ ≤ lam ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        Real.exp ((Real.pi / (4 * lam)) * (20 * T ^ 2 - 3 * ‖ξ‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hlam.le _)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (source_difference_bound cs hT hu hw ξ)
        (by positivity)
    _ = spectralBound lam T ξ := by
      simp only [spectralBound, mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      field_simp [hlam.ne']
      ring

/-- Integrability of the unrenormalized spectral majorant. -/
theorem integrable_spectralBound {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    Integrable (spectralBound (V := V) lam T) := by
  have hg := GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := V)
    (a := 3 * Real.pi / (4 * lam)) (by positivity) 0
  convert hg.const_mul
    (lam ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (5 * Real.pi * T ^ 2 / lam)) using 1
  ext ξ
  simp only [spectralBound, zero_mul, add_zero]
  congr 1
  congr 1
  ring

/-- Integrability after multiplication by the Gaussian factor defining
the spectral amplitude `D` in the manuscript. -/
theorem integrable_spectralBound_mul_exp {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    Integrable (fun ξ : V =>
      spectralBound lam T ξ * Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam))) := by
  simp_rw [spectralBound_mul_exp_eq hlam]
  have hg := GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := V)
    (a := Real.pi / (4 * lam)) (by positivity) 0
  convert hg.const_mul
    (lam ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (5 * Real.pi * T ^ 2 / lam)) using 1
  ext ξ
  simp only [zero_mul, add_zero]
  congr 1
  congr 1
  ring

/-- The square of the renormalized majorant is integrable as well, so
the eventual proof that `D` lies in `L²` needs no integrability assumption. -/
theorem integrable_sq_spectralBound_mul_exp {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    Integrable (fun ξ : V =>
      (spectralBound lam T ξ * Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam))) ^ 2) := by
  let C := lam ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (5 * Real.pi * T ^ 2 / lam)
  have he (ξ : V) :
      (spectralBound lam T ξ * Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam))) ^ 2 =
        C ^ 2 * Real.exp (-(Real.pi / (2 * lam)) * ‖ξ‖ ^ 2) := by
    rw [spectralBound_mul_exp_eq hlam, mul_pow, ← Real.exp_nat_mul]
    change C ^ 2 * _ = C ^ 2 * _
    congr 1
    congr 1
    push_cast
    field_simp [hlam.ne']
    ring
  simp_rw [he]
  simpa only [zero_mul, add_zero] using
    (GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := V)
      (a := Real.pi / (2 * lam)) (by positivity) 0).const_mul (C ^ 2)

end
end SedenionicHopf.BargmannKernelBounds
