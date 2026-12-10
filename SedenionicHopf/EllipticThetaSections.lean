import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Elliptic theta sections in Proposition 20.7

Write the integers congruent to `j` mod `d` as `j + d*m`. Factoring out the
term at `m = 0` reduces the series to the two-variable Jacobi theta function.
The two transformation laws give the periods of the weighted diagonal.
-/

namespace SedenionicHopf.EllipticThetaSections

open Complex Real

noncomputable section

/-- The term of frequency `k` in the level `d` theta construction. -/
def term (d : ℕ) (k : ℤ) (τ z : ℂ) : ℂ :=
  cexp (π * I * τ * k ^ 2 / d + 2 * π * I * k * z)

/-- The section in the residue class `j`. -/
def theta (d : ℕ) (j : Fin d) (τ z : ℂ) : ℂ :=
  ∑' m : ℤ, term d (j.val + d * m) τ z

/-- The common multiplier for translation by `τ`. -/
def multiplier (d : ℕ) (τ z : ℂ) : ℂ :=
  cexp (-π * I * d * τ - 2 * π * I * d * z)

/-- The weighted Bergman diagonal in the normalization of Proposition 20.7. -/
def diagonal (d : ℕ) (τ z : ℂ) : ℝ :=
  Real.sqrt (2 * τ.im / d) * Real.exp (-2 * π * d * z.im ^ 2 / τ.im) *
    ∑ j : Fin d, ‖theta d j τ z‖ ^ 2

variable {d : ℕ} {τ : ℂ}

private theorem term_factor (j : Fin d) (τ z : ℂ) (m : ℤ) :
    term d (j.val + d * m) τ z =
      term d j.val τ z * jacobiTheta₂_term m (d * z + j.val * τ) (d * τ) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
  unfold term jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem theta_eq_jacobi (j : Fin d) (τ z : ℂ) :
    theta d j τ z = term d j.val τ z * jacobiTheta₂ (d * z + j.val * τ) (d * τ) := by
  rw [theta, jacobiTheta₂, ← tsum_mul_left]
  exact tsum_congr (term_factor j τ z)

private theorem scaled_im_pos (hd : 0 < d) (hτ : 0 < τ.im) :
    0 < ((d : ℂ) * τ).im := by
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  positivity

/-- The defining series converges absolutely on the upper half-plane. -/
theorem summable_term (j : Fin d) (hτ : 0 < τ.im) (z : ℂ) :
    Summable (fun m : ℤ ↦ term d (j.val + d * m) τ z) := by
  simp_rw [term_factor j]
  exact (hasSum_jacobiTheta₂_term _ (scaled_im_pos j.pos hτ)).summable.mul_left _

/-- Each theta section is entire. -/
theorem differentiable_theta (j : Fin d) (hτ : 0 < τ.im) :
    Differentiable ℂ (theta d j τ) := by
  intro z
  have h : DifferentiableAt ℂ (fun w : ℂ ↦ d * w + j.val * τ) z := by fun_prop
  rw [show theta d j τ = fun w ↦ term d j.val τ w *
      jacobiTheta₂ (d * w + j.val * τ) (d * τ) from funext (theta_eq_jacobi j τ)]
  refine DifferentiableAt.mul ?_
    ((differentiableAt_jacobiTheta₂_fst _ (scaled_im_pos j.pos hτ)).comp z h)
  unfold term
  fun_prop

theorem theta_add_one (j : Fin d) (τ z : ℂ) :
    theta d j τ (z + 1) = theta d j τ z := by
  refine tsum_congr (fun m ↦ ?_)
  simp only [term, mul_add, Complex.exp_add, mul_one, mul_comm _ ((_ : ℤ) : ℂ),
    exp_int_mul_two_pi_mul_I]

theorem theta_add_tau (j : Fin d) (τ z : ℂ) :
    theta d j τ (z + τ) = multiplier d τ z * theta d j τ z := by
  rw [theta_eq_jacobi, theta_eq_jacobi, show (d : ℂ) * (z + τ) + j.val * τ =
    (d * z + j.val * τ) + d * τ by ring, jacobiTheta₂_add_left']
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  unfold term multiplier
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem multiplier_ne_zero (d : ℕ) (τ z : ℂ) : multiplier d τ z ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_multiplier (d : ℕ) (τ z : ℂ) :
    ‖multiplier d τ z‖ = Real.exp (π * d * τ.im + 2 * π * d * z.im) := by
  rw [multiplier, Complex.norm_exp]
  simp only [sub_re, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
    natCast_re, natCast_im, re_ofNat, im_ofNat]
  ring_nf

theorem diagonal_add_one (d : ℕ) (τ z : ℂ) :
    diagonal d τ (z + 1) = diagonal d τ z := by
  simp only [diagonal, theta_add_one, add_im, one_im, add_zero]

theorem diagonal_add_tau (d : ℕ) (hτ : 0 < τ.im) (z : ℂ) :
    diagonal d τ (z + τ) = diagonal d τ z := by
  simp only [diagonal, theta_add_tau, norm_mul, mul_pow, ← Finset.mul_sum, norm_multiplier,
    add_im]
  rw [← mul_assoc, mul_assoc _ (Real.exp _), sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 3
  have h : τ.im ≠ 0 := hτ.ne'
  field_simp
  ring

/-- Positivity of the Fourier diagonal excludes a common zero of the sections. -/
theorem exists_ne_zero_of_diagonal_pos {z : ℂ} (h : 0 < diagonal d τ z) :
    ∃ j : Fin d, theta d j τ z ≠ 0 := by
  by_contra! hz
  simp [diagonal, hz] at h

end

end SedenionicHopf.EllipticThetaSections
