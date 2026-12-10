import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

/-!
# The real Laplacian of a holomorphic vector's logarithmic norm

The potential is the actual real function `log ‖F z‖²`. Its first and
second real Fréchet derivatives are computed from the norm, logarithm,
and holomorphicity of `F`. The two second derivatives in the directions
`1` and `I` cancel the complex second derivative of `F` and give the
Fubini--Study Gram determinant. No Laplacian is defined by this formula.
-/

noncomputable section

namespace SedenionicHopf.FubiniStudyPotential

open Filter Complex
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The logarithmic squared norm of the actual homogeneous vector. -/
def potential (F : ℂ → E) (z : ℂ) : ℝ := Real.log (‖F z‖ ^ 2)

/-- On the existing complex Euclidean space, this is literally the
logarithm of the sum of the squared coordinate norms. -/
theorem potential_eq_log_sum {d : ℕ} (F : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    potential F z = Real.log (∑ j, ‖F z j‖ ^ 2) := by
  simp only [potential, PiLp.norm_sq_eq_of_L2]

private theorem real_fderiv_apply {F : ℂ → E} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (v : ℂ) :
    fderiv ℝ F z v = v • deriv F z := by
  rw [hF.fderiv_restrictScalars ℝ]
  simp

/-- The first real directional derivative of the logarithmic norm. -/
theorem fderiv_potential_apply {F : ℂ → E} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (h0 : F z ≠ 0) (v : ℂ) :
    fderiv ℝ (potential F) z v =
      2 * (@inner ℂ E _ (F z) (v • deriv F z)).re / ‖F z‖ ^ 2 := by
  have hn : ‖F z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hd := ((hF.hasFDerivAt.restrictScalars ℝ).norm_sq).log hn
  change fderiv ℝ (fun x => Real.log (‖F x‖ ^ 2)) z v = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply, ContinuousLinearMap.coe_restrictScalars',
    fderiv_eq_smul_deriv, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change (‖F z‖ ^ 2)⁻¹ * (2 * (@inner ℂ E _ (F z) (v • deriv F z)).re) = _
  ring

private theorem fderiv_quotient_apply {a b : ℂ → ℝ} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (h0 : b z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun x => a x / b x) z v =
      (fderiv ℝ a z v * b z - a z * fderiv ℝ b z v) / (b z) ^ 2 := by
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt z hb.hasFDerivAt
  have hd := ha.hasFDerivAt.mul hi
  dsimp only [Function.comp_def] at hd
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  field_simp
  ring

variable [CompleteSpace E]

/-- Holomorphicity and nonvanishing give the real regularity needed to
differentiate the logarithmic norm twice. -/
theorem contDiffAt_potential {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U)
    (h0 : F z ≠ 0) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (potential F) z := by
  have hc : ContDiffAt ℂ k F z := (hF.contDiffOn hU).contDiffAt (hU.mem_nhds hz)
  exact ((hc.restrict_scalars ℝ).norm_sq ℝ).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))

/-- A diagonal entry of the actual second real Fréchet derivative.
The term involving `deriv (deriv F)` has not been discarded. -/
theorem second_fderiv_potential_apply {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U)
    (h0 : F z ≠ 0) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (potential F)) z v v =
      (2 * (‖v • deriv F z‖ ^ 2 +
          (@inner ℂ E _ (F z) ((v * v) • deriv (deriv F) z)).re) * ‖F z‖ ^ 2 -
        4 * (@inner ℂ E _ (F z) (v • deriv F z)).re ^ 2) / ‖F z‖ ^ 4 := by
  have hf : DifferentiableAt ℂ F z := (hF z hz).differentiableAt (hU.mem_nhds hz)
  have hdf : DifferentiableAt ℂ (deriv F) z :=
    (hF.deriv hU z hz).differentiableAt (hU.mem_nhds hz)
  have hfr := hf.restrictScalars ℝ
  have hdfr := hdf.restrictScalars ℝ
  have hnr : ‖F z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hgrad : DifferentiableAt ℝ (fderiv ℝ (potential F)) z :=
    ((contDiffAt_potential hU hF hz h0 2).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have heq : (fun x => fderiv ℝ (potential F) x v) =ᶠ[𝓝 z]
      (fun x => 2 * ⟪F x, v • deriv F x⟫ / ‖F x‖ ^ 2) := by
    filter_upwards [hU.mem_nhds hz, hf.continuousAt.eventually_ne h0] with x hx hx0
    exact fderiv_potential_apply ((hF x hx).differentiableAt (hU.mem_nhds hx)) hx0 v
  have happ : fderiv ℝ (fun x => fderiv ℝ (potential F) x v) z v =
      fderiv ℝ (fderiv ℝ (potential F)) z v v := by
    rw [fderiv_clm_apply hgrad (differentiableAt_const v)]
    simp
  rw [← happ, heq.fderiv_eq]
  have hn := (hfr.inner ℝ (hdfr.const_smul v)).const_mul 2
  rw [fderiv_quotient_apply hn (hfr.norm_sq ℝ) hnr]
  rw [fderiv_const_mul (hfr.inner ℝ (hdfr.const_smul v))]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_inner_apply ℝ hfr (hdfr.const_smul v)]
  rw [fderiv_const_smul hdfr]
  simp only [ContinuousLinearMap.smul_apply]
  rw [real_fderiv_apply hf, real_fderiv_apply hdf]
  rw [(hfr.hasFDerivAt.norm_sq).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply, smul_eq_mul]
  rw [real_fderiv_apply hf]
  simp only [← mul_smul, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
  change (2 * ((@inner ℂ E _ (F z) ((v * v) • deriv (deriv F) z)).re +
      ‖v • deriv F z‖ ^ 2) * ‖F z‖ ^ 2 -
      2 * (@inner ℂ E _ (F z) (v • deriv F z)).re *
        (2 * (@inner ℂ E _ (F z) (v • deriv F z)).re)) / (‖F z‖ ^ 2) ^ 2 = _
  ring

/-- The planar Fubini--Study formula, computed from the two second real
Fréchet derivatives of the actual potential. -/
theorem laplacian_potential {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U)
    (h0 : F z ≠ 0) :
    fderiv ℝ (fderiv ℝ (potential F)) z 1 1 +
        fderiv ℝ (fderiv ℝ (potential F)) z I I =
      4 * (‖deriv F z‖ ^ 2 * ‖F z‖ ^ 2 -
        ‖@inner ℂ E _ (F z) (deriv F z)‖ ^ 2) / ‖F z‖ ^ 4 := by
  rw [second_fderiv_potential_apply hU hF hz h0 1,
    second_fderiv_potential_apply hU hF hz h0 I]
  simp only [one_mul, one_smul, I_mul_I, neg_smul, inner_neg_right,
    Complex.neg_re, norm_smul, norm_I, inner_smul_right, Complex.mul_re,
    I_re, I_im, zero_mul, one_mul, zero_sub, neg_sq]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

omit [CompleteSpace E] in
/-- The Gram determinant in the Fubini--Study formula is nonnegative. -/
theorem gram_nonneg (u v : E) :
    0 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 - ‖@inner ℂ E _ u v‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  have hs := pow_le_pow_left₀ (norm_nonneg (@inner ℂ E _ u v)) h 2
  nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- Nonnegativity of the actual real Laplacian of the potential. -/
theorem laplacian_potential_nonneg {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U)
    (h0 : F z ≠ 0) :
    0 ≤ fderiv ℝ (fderiv ℝ (potential F)) z 1 1 +
      fderiv ℝ (fderiv ℝ (potential F)) z I I := by
  rw [laplacian_potential hU hF hz h0]
  exact div_nonneg (mul_nonneg (by norm_num) (gram_nonneg _ _)) (by positivity)

/-- The same real Laplacian identity with the potential written as its
literal finite coordinate sum on `EuclideanSpace ℂ (Fin d)`. -/
theorem laplacian_log_sum_norm_sq {d : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin d)}
    {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hz : z ∈ U) (h0 : F z ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun w => Real.log (∑ j, ‖F w j‖ ^ 2))) z 1 1 +
        fderiv ℝ (fderiv ℝ (fun w => Real.log (∑ j, ‖F w j‖ ^ 2))) z I I =
      4 * (‖deriv F z‖ ^ 2 * ‖F z‖ ^ 2 -
        ‖@inner ℂ (EuclideanSpace ℂ (Fin d)) _ (F z) (deriv F z)‖ ^ 2) / ‖F z‖ ^ 4 := by
  have hp : potential F = (fun w => Real.log (∑ j, ‖F w j‖ ^ 2)) :=
    funext (potential_eq_log_sum F)
  rw [← hp]
  exact laplacian_potential hU hF hz h0

end SedenionicHopf.FubiniStudyPotential
