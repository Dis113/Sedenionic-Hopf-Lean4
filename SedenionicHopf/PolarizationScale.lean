import SedenionicHopf.ExponentialAbsorption
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit parameters for the growing-separation estimate

A quadratic holomorphic barrier only needs 8A ≤ Q² and Q ≥ 4. The
coefficient in the conclusion is affine in the input prefactor.
-/

namespace SedenionicHopf.PolarizationScale

noncomputable section

def height (A : ℝ) : ℝ := Real.sqrt (2 * A / Real.pi) / 2

def penalty (A r : ℝ) : ℝ := (Real.sqrt A - Real.sqrt (Real.pi / 2) * r) ^ 2

def edge (P : ℝ) : ℝ := (Real.exp 1 + 1) * (1 + P)

def cost (P : ℝ) : ℝ := Real.exp 2 * edge P

theorem height_pos {A : ℝ} (hA : 0 < A) : 0 < height A := by
  unfold height
  positivity

theorem height_sq {A : ℝ} (hA : 0 ≤ A) : 2 * Real.pi * height A ^ 2 = A := by
  rw [height, div_pow, Real.sq_sqrt (by positivity)]
  have := Real.pi_pos
  field_simp
  ring

theorem fits_box {Q A : ℝ} (hQ : 4 ≤ Q) (hA : 0 < A) (hAQ : 8 * A ≤ Q ^ 2) :
    height A ≤ Q ^ 2 / 8 ∧ 2 * A * height A ^ 2 ≤ (Q ^ 2 / 2) ^ 2 := by
  have hp := Real.two_le_pi
  have hH : height A ^ 2 ≤ A / 2 := by
    nlinarith [height_sq hA.le, mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (height A))]
  constructor
  · have h : height A ≤ Q / 4 := by nlinarith
    nlinarith
  · calc
      _ ≤ 2 * (Q ^ 2 / 8) * (Q ^ 2 / 16) := by
        have hu : A ≤ Q ^ 2 / 8 := by linarith
        have hv : height A ^ 2 ≤ Q ^ 2 / 16 := by linarith
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (Q ^ 2)]

theorem height_product {A : ℝ} (hA : 0 ≤ A) :
    Real.sqrt (Real.pi / 2) * (2 * height A) = Real.sqrt A := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq hA (by unfold height; positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [height_sq hA, show (Real.pi / 2) * (2 * height A) ^ 2 =
    2 * Real.pi * height A ^ 2 by ring]

theorem penalty_le {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hrA : r ≤ Real.sqrt (2 * A / Real.pi)) : penalty A r ≤ A := by
  have hu : r ≤ 2 * height A := by unfold height; linarith
  have hs := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (Real.pi / 2))
  rw [height_product hA] at hs
  unfold penalty
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_self _ (by positivity)) 2).trans_eq
    (Real.sq_sqrt hA)

theorem square_completion {A : ℝ} (hA : 0 < A) (r : ℝ) :
    -Real.pi * r ^ 2 / 2 + (-A + 2 * A * (r / 2) / height A + 1) =
      1 + -(penalty A r) := by
  have hh : 2 * A * (r / 2) / height A = 2 * Real.sqrt A * Real.sqrt (Real.pi / 2) * r := by
    apply (div_eq_iff (height_pos hA).ne').mpr
    calc
      _ = (Real.sqrt A) * (Real.sqrt A) * r := by rw [Real.mul_self_sqrt hA.le]; ring
      _ = _ := by conv_lhs => arg 1; arg 2; rw [← height_product hA.le]
                  ring
  rw [hh, penalty, sub_sq, mul_pow (Real.sqrt _), Real.sq_sqrt hA.le, Real.sq_sqrt (by positivity)]
  ring

theorem edge_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ edge P := by unfold edge; positivity

theorem cost_ge {P : ℝ} (hP : 0 ≤ P) : P ≤ cost P := by
  have h2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have he : P ≤ edge P := by
    unfold edge
    nlinarith [Real.exp_pos 1, mul_nonneg (Real.exp_pos 1).le hP]
  exact he.trans (le_mul_of_one_le_left (edge_nonneg hP) h2)

private theorem exp_linear {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.exp δ ≤ 1 + Real.exp 1 * δ := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ)) (Real.exp_pos δ).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hδ]

/-- The normalized diagonal error and the term from the maximum principle
are controlled by one explicit coefficient. -/
theorem combine {P A r f : ℝ} (hP : 0 ≤ P) (hA : 0 < A)
    (hsmall : P * Real.exp (-A) ≤ 1)
    (hf : f ≤ edge P * Real.exp (-A + 2 * A * (r / 2) / height A + 1)) :
    Real.exp (P * Real.exp (-A)) * Real.exp (-Real.pi * r ^ 2 / 2) * (1 + f) ≤
      (1 + cost P * Real.exp (-A)) * Real.exp (-Real.pi * r ^ 2 / 2) +
        cost P * Real.exp (-penalty A r) := by
  have hD : Real.exp 1 * P ≤ cost P := by
    refine le_trans ?_ (le_mul_of_one_le_left (edge_nonneg hP) (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)))
    unfold edge
    nlinarith [Real.exp_pos 1]
  have hlin := exp_linear (by positivity) hsmall
  rw [← mul_assoc] at hlin
  rw [mul_add, mul_one]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hlin.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le) _)) (Real.exp_pos _).le
  · have hK := edge_nonneg hP
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
    calc
      _ ≤ Real.exp 1 * Real.exp (-Real.pi * r ^ 2 / 2) *
          (edge P * Real.exp (-A + 2 * A * (r / 2) / height A + 1)) := by
        gcongr
      _ = edge P * Real.exp 1 * (Real.exp (-Real.pi * r ^ 2 / 2) *
          Real.exp (-A + 2 * A * (r / 2) / height A + 1)) := by ring
      _ = _ := by
        rw [← Real.exp_add, square_completion hA, Real.exp_add, cost,
          show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        ring

end
end SedenionicHopf.PolarizationScale
