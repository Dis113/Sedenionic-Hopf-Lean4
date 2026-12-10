import SedenionicHopf.PolarizedKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Holomorphy and continuity of the polarized kernel

After removing the common Bargmann factor, the Fourier terms and their
first complex derivatives admit summable majorants on every bounded set.
-/

namespace SedenionicHopf.PolarizedHolomorphic

open Real Metric PolarizedMultiplier PolarizedKernel
open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def term (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (r : ι → ℤ) (z w : E) : ℂ :=
  chi q B r * Complex.exp (π * (q : ℂ) *
    (⟪point b r, z⟫_ℂ - ⟪w, point b r⟫_ℂ - (‖point b r‖ : ℂ)^2 / 2))

private theorem term_deriv (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (r : ι → ℤ) (z w : E) :
    HasFDerivAt (fun y => term q b B r y w)
      (term q b B r z w • ((π * (q : ℂ)) • innerSL ℂ (point b r))) z := by
  unfold term
  rw [mul_smul]
  exact (((((innerSL ℂ (point b r)).hasFDerivAt.sub_const ⟪w, point b r⟫_ℂ).sub_const
    ((‖point b r‖ : ℂ)^2 / 2)).const_mul (π * (q : ℂ))).cexp.const_mul (chi q B r))

private theorem bound_aux {R : ℝ} {z w : E} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (v : E) :
    (⟪v, z⟫_ℂ).re - (⟪w, v⟫_ℂ).re - ‖v‖^2 / 2 ≤ 4 * R^2 - ‖v‖^2 / 4 := by
  have ha := (Complex.abs_re_le_norm ⟪v, z⟫_ℂ).trans
    ((norm_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  have hb := (Complex.abs_re_le_norm ⟪w, v⟫_ℂ).trans
    ((norm_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
  linarith only [(abs_le.mp ha).2, (abs_le.mp hb).1, sq_nonneg (4 * R - ‖v‖)]

private theorem norm_term_le (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (r : ι → ℤ)
    {R : ℝ} {z w : E} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖term q b B r z w‖ ≤
      exp (π * q * (4 * R^2)) * exp (-(π * q / 4) * ‖point b r‖^2) := by
  rw [term, norm_mul, norm_chi, one_mul, Complex.norm_exp, ← exp_add, exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (bound_aux hz hw (point b r))
    (show 0 ≤ π * q by positivity)
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  linarith only [h]

private theorem norm_deriv_le (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (r : ι → ℤ)
    {R : ℝ} {z w : E} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖term q b B r z w • ((π * (q : ℂ)) • innerSL ℂ (point b r))‖ ≤
      (exp (π * q * (4 * R^2)) * (π * q)) *
        (‖point b r‖ ^ 1 * exp (-(π * q / 4) * ‖point b r‖^2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, norm_mul,
    Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos pi_pos]
  refine (mul_le_mul (norm_term_le q b B r hz hw)
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (point b r) u)
      (show 0 ≤ π * q by positivity)) (by positivity) (by positivity)).trans_eq ?_
  ring

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : ℕ} {b : ι → E} {μ : ℝ}

omit [LinearOrder ι] in
private theorem summable_majorant (hq : 0 < q) (hμ : 0 < μ)
    (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) (R : ℝ) :
    Summable (fun r => exp (π * q * (4 * R^2)) *
      exp (-(π * q / 4) * ‖point b r‖^2)) := by
  simpa only [pow_zero, one_mul] using
    (PolarizedGaussian.summable_weight (sqrt_pos.mpr hμ) (point_separated hmin)
      (show 0 < π * q / 4 by positivity) 0).mul_left (exp (π * q * (4 * R^2)))

/-- Holomorphy of the actual kernel in its first variable. -/
theorem differentiable_kernel (n : ℕ) {q : ℕ} (hq : 0 < q) {b : ι → E}
    (B : ι → ι → ℤ) {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    (w : E) : Differentiable ℂ (fun z => kernel n q b B z w) := by
  simp_rw [kernel_eq]
  refine Differentiable.mul ?_ ?_
  · exact (((innerSL ℂ w).differentiable.const_mul (π * (q : ℂ))).cexp).const_mul _
  intro z
  let R := ‖z‖ + ‖w‖ + 1
  have hz : ‖z‖ < R := by dsimp [R]; linarith [norm_nonneg w]
  have hw : ‖w‖ ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hz' : z ∈ ball (0 : E) R := by simpa using hz
  have hu := (PolarizedGaussian.summable_weight (sqrt_pos.mpr hμ) (point_separated hmin)
    (show 0 < π * q / 4 by positivity) 1).mul_left (exp (π * q * (4 * R^2)) * (π * q))
  have hs : Summable (fun r => term q b B r z w) :=
    (summable_majorant hq hμ hmin R).of_norm_bounded _ fun r => norm_term_le q b B r hz.le hw
  exact (hasFDerivAt_tsum_of_isPreconnected (f := fun r y => term q b B r y w)
    (f' := fun r y => term q b B r y w • ((π * (q : ℂ)) • innerSL ℂ (point b r)))
    hu isOpen_ball (convex_ball (0 : E) R).isPreconnected
    (fun r y _ => term_deriv q b B r y w)
    (fun r y hy => norm_deriv_le q b B r (mem_ball_zero_iff.mp hy).le hw)
    hz' hs hz').differentiableAt

/-- Joint continuity in both arguments, including the diagonal. -/
theorem continuous_kernel (n : ℕ) {q : ℕ} (hq : 0 < q) {b : ι → E}
    (B : ι → ι → ℤ) {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    Continuous (fun p : E × E => kernel n q b B p.1 p.2) := by
  simp_rw [kernel_eq]
  refine Continuous.mul (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro p
  let R := ‖p‖ + 1
  have hp : p ∈ ball (0 : E × E) R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
  have h := continuousOn_tsum (f := fun r (x : E × E) => term q b B r x.1 x.2)
    (s := ball 0 R) (fun r => by unfold term; fun_prop)
    (summable_majorant hq hμ hmin R) (fun r x hx => norm_term_le q b B r
      ((norm_fst_le x).trans (mem_ball_zero_iff.mp hx).le)
      ((norm_snd_le x).trans (mem_ball_zero_iff.mp hx).le))
  exact h.continuousAt (isOpen_ball.mem_nhds hp)

end

end SedenionicHopf.PolarizedHolomorphic
