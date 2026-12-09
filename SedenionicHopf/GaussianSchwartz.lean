import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Actual Gaussian Schwartz functions

This file constructs the Gaussian and the elementary polynomial Gaussian as
Schwartz maps. Membership is proved from polynomial bounds for the derivatives
of the quadratic exponent and the higher chain rule. No Schwartz membership
assumption is needed.
-/

noncomputable section

namespace SedenionicHopf.GaussianSchwartz

open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every affine function of the squared norm has temperate growth. -/
theorem hasTemperateGrowth_affine_norm_sq (a b : ℝ) :
    Function.HasTemperateGrowth (fun x : V => a + b * ‖x‖ ^ 2) := by
  have hd (x : V) : HasFDerivAt (fun x : V => a + b * ‖x‖ ^ 2)
      ((2 * b) • innerSL ℝ x) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul b).const_add a using 1
    ext y
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hder : fderiv ℝ (fun x : V => a + b * ‖x‖ ^ 2) =
      ((2 * b) • innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) := by
    funext x
    exact (hd x).fderiv
  apply Function.HasTemperateGrowth.of_fderiv
    (by rw [hder]; exact ContinuousLinearMap.hasTemperateGrowth _)
    (fun x => (hd x).differentiableAt) (k := 2) (C := |a| + |b|)
  intro x
  have h₁ : 1 ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg x])
  have h₂ : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2
  calc
    ‖a + b * ‖x‖ ^ 2‖ ≤ ‖a‖ + ‖b * ‖x‖ ^ 2‖ := norm_add_le _ _
    _ = |a| + |b| * ‖x‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |a| * (1 + ‖x‖) ^ 2 + |b| * (1 + ‖x‖) ^ 2 := by
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)
    _ = (|a| + |b|) * (1 + ‖x‖) ^ 2 := by ring

/-- A uniform elementary bound for every polynomial weight times a Gaussian. -/
theorem polynomial_weight_gaussian_le {b : ℝ} (hb : 0 < b) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ N * Real.exp (-b * t ^ 2) ≤
      Real.exp ((N : ℝ) ^ 2 / (4 * b)) := by
  have hp : (1 + t) ^ N ≤ Real.exp ((N : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp t) N
  have hq : (N : ℝ) * t + -b * t ^ 2 ≤ (N : ℝ) ^ 2 / (4 * b) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * b)).2
    nlinarith [sq_nonneg (2 * b * t - (N : ℝ))]
  calc
    (1 + t) ^ N * Real.exp (-b * t ^ 2) ≤
        Real.exp ((N : ℝ) * t) * Real.exp (-b * t ^ 2) := by gcongr
    _ = Real.exp ((N : ℝ) * t + -b * t ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((N : ℝ) ^ 2 / (4 * b)) := Real.exp_le_exp.mpr hq

private theorem norm_iteratedFDeriv_real_exp (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : iteratedDeriv n Real.exp = Real.exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul n 1
  rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]

/-- The real Gaussian, with every Schwartz seminorm proved finite. -/
def realGaussianSchwartz (b : ℝ) (hb : 0 < b) : SchwartzMap V ℝ where
  toFun x := Real.exp (-b * ‖x‖ ^ 2)
  smooth' := by
    have hf := (hasTemperateGrowth_affine_norm_sq (V := V) 0 (-b)).1
    simpa only [zero_add] using Real.contDiff_exp.comp hf
  decay' := by
    intro k n
    have hf : Function.HasTemperateGrowth (fun x : V => -b * ‖x‖ ^ 2) := by
      simpa only [zero_add] using hasTemperateGrowth_affine_norm_sq (V := V) 0 (-b)
    obtain ⟨l, C, hC, hbound⟩ := hf.norm_iteratedFDeriv_le_uniform_aux n
    refine ⟨(n.factorial : ℝ) * (C + 1) ^ n *
      Real.exp (((k + l * n : ℕ) : ℝ) ^ 2 / (4 * b)), ?_⟩
    intro x
    let D : ℝ := (C + 1) * (1 + ‖x‖) ^ l
    have hD₁ : 1 ≤ D := by
      dsimp only [D]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg x]))
    have hd : ‖iteratedFDeriv ℝ n (fun x : V => Real.exp (-b * ‖x‖ ^ 2)) x‖ ≤
        (n.factorial : ℝ) * Real.exp (-b * ‖x‖ ^ 2) * D ^ n := by
      apply norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1 (by exact_mod_cast le_top) x
      · intro i hi
        exact (norm_iteratedFDeriv_real_exp i _).le
      · intro i hi hin
        calc
          ‖iteratedFDeriv ℝ i (fun x : V => -b * ‖x‖ ^ 2) x‖ ≤
              C * (1 + ‖x‖) ^ l := hbound i hin x
          _ ≤ D := by dsimp only [D]; gcongr; linarith
          _ ≤ D ^ i := le_self_pow₀ hD₁ (by omega)
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V => Real.exp (-b * ‖x‖ ^ 2)) x‖ ≤
          (1 + ‖x‖) ^ k * ((n.factorial : ℝ) * Real.exp (-b * ‖x‖ ^ 2) * D ^ n) := by
            gcongr
            exact le_add_of_nonneg_left zero_le_one
      _ = (n.factorial : ℝ) * (C + 1) ^ n *
          ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-b * ‖x‖ ^ 2)) := by
            dsimp only [D]
            rw [mul_pow, ← pow_mul, pow_add]
            ring
      _ ≤ (n.factorial : ℝ) * (C + 1) ^ n *
          Real.exp (((k + l * n : ℕ) : ℝ) ^ 2 / (4 * b)) := by
            gcongr
            exact polynomial_weight_gaussian_le hb _ (norm_nonneg x)

@[simp] theorem realGaussianSchwartz_apply (b : ℝ) (hb : 0 < b) (x : V) :
    realGaussianSchwartz b hb x = Real.exp (-b * ‖x‖ ^ 2) := rfl

/-- Inclusion of a real Schwartz function into the complex numbers. -/
def ofRealSchwartz (f : SchwartzMap V ℝ) : SchwartzMap V ℂ where
  toFun x := (f x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp f.smooth'
  decay' := by
    intro k n
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, fun x => ?_⟩
    have hn : ‖iteratedFDeriv ℝ n (fun x : V => (f x : ℂ)) x‖ =
        ‖iteratedFDeriv ℝ n f x‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left f.smooth'.contDiffAt
        (by exact_mod_cast le_top)
    rw [hn]
    exact hC x

@[simp] theorem ofRealSchwartz_apply (f : SchwartzMap V ℝ) (x : V) :
    ofRealSchwartz f x = (f x : ℂ) := rfl

/-- The literal complex-valued Gaussian as a Schwartz map. -/
def gaussianSchwartz (b : ℝ) (hb : 0 < b) : SchwartzMap V ℂ :=
  ofRealSchwartz (realGaussianSchwartz b hb)

@[simp] theorem gaussianSchwartz_apply (b : ℝ) (hb : 0 < b) (x : V) :
    gaussianSchwartz b hb x = Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp only [gaussianSchwartz, ofRealSchwartz_apply, realGaussianSchwartz_apply,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]

/-- Multiplication of the real Gaussian by the actual polynomial `1 - ‖x‖²`. -/
def realPolynomialGaussianSchwartz (b : ℝ) (hb : 0 < b) : SchwartzMap V ℝ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
    (hasTemperateGrowth_affine_norm_sq (V := V) 1 (-1)) (realGaussianSchwartz b hb)

@[simp] theorem realPolynomialGaussianSchwartz_apply (b : ℝ) (hb : 0 < b) (x : V) :
    realPolynomialGaussianSchwartz b hb x = (1 - ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := by
  change Real.exp (-b * ‖x‖ ^ 2) * (1 + -1 * ‖x‖ ^ 2) = _
  ring

/-- The elementary polynomial Gaussian used in the Fourier test, bundled as a Schwartz map. -/
def polynomialGaussianSchwartz (b : ℝ) (hb : 0 < b) : SchwartzMap V ℂ :=
  ofRealSchwartz (realPolynomialGaussianSchwartz b hb)

@[simp] theorem polynomialGaussianSchwartz_apply (b : ℝ) (hb : 0 < b) (x : V) :
    polynomialGaussianSchwartz b hb x =
      (1 - (‖x‖ : ℂ) ^ 2) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp only [polynomialGaussianSchwartz, ofRealSchwartz_apply,
    realPolynomialGaussianSchwartz_apply, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

end SedenionicHopf.GaussianSchwartz
