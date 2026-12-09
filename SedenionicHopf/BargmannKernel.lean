import SedenionicHopf.ComplexStructure
import SedenionicHopf.GaussianLinearSource

/-!
# Fourier covariance of the elementary Bargmann pair kernel

This is the kernel computation underlying the first identity in Lemma
20.9. The source variables `u,w` are arbitrary. The function being
transformed is the literal product of two Bargmann exponentials and the
Gaussian phase in the manuscript. Its Fourier formula follows from
Gaussian integration with a mixed real and imaginary source.
-/

namespace SedenionicHopf.BargmannKernel

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The literal elementary kernel occurring after expansion of the two
compactly supported Bargmann integrals. -/
def pairKernel (cs : ComplexStructure V) (lam : ℝ) (h u w x : V) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (lam : ℂ) * (⟪x, cs.J h⟫ : ℂ) -
      ((Real.pi * lam : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2 + (‖h‖ : ℂ) ^ 2 / 4)) *
    conj (Complex.exp ((Real.pi : ℂ) * cs.hermitian (x - (1 / 2 : ℝ) • h) u)) *
    Complex.exp ((Real.pi : ℂ) * cs.hermitian (x + (1 / 2 : ℝ) • h) w)

private def offsetExponent (cs : ComplexStructure V) (lam : ℝ) (h u w : V) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) *
      ((⟪h, w - u⟫ : ℂ) + Complex.I * (⟪h, cs.J (u + w)⟫ : ℂ)) -
    ((Real.pi * lam / 4 : ℝ) : ℂ) * (‖h‖ : ℂ) ^ 2

/-- Joint continuity, with the spatial variable first and the two source
variables second, as needed for Fubini over the source pair. -/
theorem continuous_pairKernel (cs : ComplexStructure V) (lam : ℝ) (h : V) :
    Continuous (fun p : V × (V × V) => pairKernel cs lam h p.2.1 p.2.2 p.1) := by
  have hconj : Continuous (conj : ℂ → ℂ) := continuous_star
  unfold pairKernel ComplexStructure.hermitian
  fun_prop

theorem norm_pairKernel (cs : ComplexStructure V) (lam : ℝ) (h u w x : V) :
    ‖pairKernel cs lam h u w x‖ =
      Real.exp (-(Real.pi * lam) * (‖x‖ ^ 2 + ‖h‖ ^ 2 / 4) +
        Real.pi * ⟪x - (1 / 2 : ℝ) • h, u⟫ +
        Real.pi * ⟪x + (1 / 2 : ℝ) • h, w⟫) := by
  simp only [pairKernel, norm_mul, RCLike.norm_conj, Complex.norm_exp]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, cs.hermitian_re, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add]
  ring

@[simp] theorem pairKernel_zero_h (cs : ComplexStructure V) (lam : ℝ) (u w x : V) :
    pairKernel cs lam 0 u w x =
      Complex.exp (-((Real.pi * lam : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) *
        conj (Complex.exp ((Real.pi : ℂ) * cs.hermitian x u)) *
        Complex.exp ((Real.pi : ℂ) * cs.hermitian x w) := by
  simp [pairKernel]

private theorem pairKernel_gaussian (cs : ComplexStructure V) (lam : ℝ)
    (h u w x : V) :
    pairKernel cs lam h u w x = Complex.exp (offsetExponent cs lam h u w) *
      GaussianLinearSource.kernel lam (u + w) (cs.J (w - u) + lam • cs.J h) x := by
  simp only [pairKernel, ← Complex.exp_conj, GaussianLinearSource.kernel,
    ← Complex.exp_add]
  congr 1
  simp only [offsetExponent, ComplexStructure.hermitian, inner_sub_left,
    inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, map_add, map_sub, map_smul,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Absolute integrability is a consequence of the actual Gaussian form. -/
theorem integrable_pairKernel (cs : ComplexStructure V) {lam : ℝ}
    (hlam : 0 < lam) (h u w : V) : Integrable (pairKernel cs lam h u w) := by
  have hg := (GaussianLinearSource.integrable_kernel hlam (u + w)
    (cs.J (w - u) + lam • cs.J h)).const_mul (Complex.exp (offsetExponent cs lam h u w))
  convert hg using 1
  ext x
  exact pairKernel_gaussian cs lam h u w x

private theorem fourier_pairKernel_eq (cs : ComplexStructure V) {lam : ℝ}
    (hlam : 0 < lam) (h u w ξ : V) :
    𝓕 (pairKernel cs lam h u w) ξ = Complex.exp (offsetExponent cs lam h u w) *
      ((lam ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖u + w‖ : ℂ) ^ 2 - (‖cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ‖ : ℂ) ^ 2 +
            2 * Complex.I * (⟪u + w, cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ⟫ : ℂ))) := by
  rw [Real.fourierIntegral_eq']
  simp only [smul_eq_mul]
  have he (x : V) :
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) *
          pairKernel cs lam h u w x =
        Complex.exp (offsetExponent cs lam h u w) *
          GaussianLinearSource.kernel lam (u + w)
            (cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ) x := by
    rw [pairKernel_gaussian]
    calc
      _ = Complex.exp (offsetExponent cs lam h u w) *
          (Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) *
            GaussianLinearSource.kernel lam (u + w) (cs.J (w - u) + lam • cs.J h) x) := by ring
      _ = _ := by
        congr 1
        rw [GaussianLinearSource.kernel, GaussianLinearSource.kernel, ← Complex.exp_add]
        congr 1
        simp only [inner_sub_right, real_inner_smul_right]
        push_cast
        ring
  simp_rw [he]
  rw [integral_const_mul, GaussianLinearSource.integral_kernel hlam]
  ring

/-- The literal Fourier integral at zero displacement, including the
Euclidean Gaussian prefactor in the full real dimension. -/
theorem fourier_pairKernel_zero (cs : ComplexStructure V) {lam : ℝ}
    (hlam : 0 < lam) (u w ξ : V) :
    𝓕 (pairKernel cs lam 0 u w) ξ =
      ((lam ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖u + w‖ : ℂ) ^ 2 - (‖cs.J (w - u) - (2 : ℝ) • ξ‖ : ℂ) ^ 2 +
            2 * Complex.I * (⟪u + w, cs.J (w - u) - (2 : ℝ) • ξ⟫ : ℂ))) := by
  simpa [offsetExponent] using fourier_pairKernel_eq cs hlam 0 u w ξ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem exponent_shift (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    (h u w ξ : V) :
    offsetExponent cs lam h u w + ((Real.pi / (4 * lam) : ℝ) : ℂ) *
        ((‖u + w‖ : ℂ) ^ 2 - (‖cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ‖ : ℂ) ^ 2 +
          2 * Complex.I * (⟪u + w, cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ⟫ : ℂ)) =
      ((Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2 : ℝ) : ℂ) +
        ((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖u + w‖ : ℂ) ^ 2 - (‖cs.J (w - u) - (2 : ℝ) • ξ‖ : ℂ) ^ 2 +
            2 * Complex.I * (⟪u + w, cs.J (w - u) - (2 : ℝ) • ξ⟫ : ℂ)) := by
  have hC : cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ =
      (cs.J (w - u) - (2 : ℝ) • ξ) + lam • cs.J h := by abel
  have hskew : ⟪u + w, cs.J h⟫ = -⟪h, cs.J (u + w)⟫ := by
    rw [cs.inner_J_right]
    congr 1
    exact real_inner_comm _ _
  have hcomm : ⟪w - u, h⟫ = ⟪h, w - u⟫ := real_inner_comm _ _
  rw [hC]
  simp only [offsetExponent, ← Complex.ofReal_pow, norm_add_sq_real,
    inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    cs.inner_J_J, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, cs.norm_J, hskew, hcomm]
  push_cast
  have hne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  field_simp [hne]
  ring

/-- The Fourier covariance needed for Lemma 20.9, proved for every actual
elementary Bargmann source pair. No correlation identity is assumed. -/
theorem fourier_pairKernel_shift (cs : ComplexStructure V) {lam : ℝ}
    (hlam : 0 < lam) (h u w ξ : V) :
    𝓕 (pairKernel cs lam h u w) ξ =
      (Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) : ℂ) *
        𝓕 (pairKernel cs lam 0 u w) ξ := by
  rw [fourier_pairKernel_eq cs hlam, fourier_pairKernel_zero cs hlam, Complex.ofReal_exp]
  calc
    _ = ((lam ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (offsetExponent cs lam h u w + ((Real.pi / (4 * lam) : ℝ) : ℂ) *
          ((‖u + w‖ : ℂ) ^ 2 - (‖cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ‖ : ℂ) ^ 2 +
            2 * Complex.I * (⟪u + w, cs.J (w - u) + lam • cs.J h - (2 : ℝ) • ξ⟫ : ℂ))) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by
      rw [exponent_shift cs hlam, Complex.exp_add]
      ring

end
end SedenionicHopf.BargmannKernel
