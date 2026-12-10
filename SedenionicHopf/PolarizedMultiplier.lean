import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Semicharacters and factors of automorphy in Proposition 20.6

An integral imaginary Gram matrix determines the signs in any ordered
family of generators. The Hermitian pairing used in the manuscript is
linear in its first variable, so we reverse the arguments of Lean's inner
product. No choice of fundamental cell is needed for the cocycle law or
for invariance of the weighted norm.
-/

namespace SedenionicHopf.PolarizedMultiplier

open scoped InnerProductSpace
open Real

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def upper (B : ι → ι → ℤ) (r s : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then r i * s j * B i j else 0

def pairing (B : ι → ι → ℤ) (r s : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, r i * s j * B i j

def chi (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) : ℂ :=
  (-1 : ℂ) ^ ((q : ℤ) * upper B r r)

theorem pairing_eq {B : ι → ι → ℤ} (hB : ∀ i j, B j i = -B i j)
    (r s : ι → ℤ) : pairing B r s = upper B r s - upper B s r := by
  unfold pairing upper
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, not_lt_of_gt h]
  · subst j
    have hi : B i i = 0 := by linarith [hB i i]
    simp [hi]
  · rw [if_neg (not_lt_of_gt h), if_pos h, hB i j]
    ring

private theorem upper_add (B : ι → ι → ℤ) (r s : ι → ℤ) :
    upper B (r+s) (r+s) = upper B r r + upper B s s + upper B r s + upper B s r := by
  unfold upper
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  split <;> ring

theorem norm_chi (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) : ‖chi q B r‖ = 1 := by
  simp [chi, norm_zpow]

theorem chi_add (q : ℕ) {B : ι → ι → ℤ} (hB : ∀ i j, B j i = -B i j)
    (r s : ι → ℤ) :
    chi q B (r+s) = chi q B r * chi q B s *
      Complex.exp (π * Complex.I * q * pairing B r s) := by
  simp only [chi, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  conv_rhs =>
    rw [← mul_one (Complex.exp _ * Complex.exp _ * Complex.exp _),
      ← Complex.exp_int_mul_two_pi_mul_I ((q : ℤ) * upper B s r)]
  simp only [← Complex.exp_add, pairing_eq hB, upper_add]
  congr 1
  push_cast
  ring

/-- A lattice point in the chosen integer coordinates. -/
def point (b : ι → E) (r : ι → ℤ) : E := ∑ i, (r i : ℂ) • b i

omit [LinearOrder ι] in
theorem point_add (b : ι → E) (r s : ι → ℤ) :
    point b (r+s) = point b r + point b s := by
  simp [point, add_smul, Finset.sum_add_distrib]

omit [LinearOrder ι] in
theorem pairing_im {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (r s : ι → ℤ) :
    (⟪point b s, point b r⟫_ℂ).im = pairing B r s := by
  unfold point pairing
  rw [inner_sum, Complex.im_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, Complex.im_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp [Complex.mul_im, hB]
  ring

theorem chi_add_im (q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (r s : ι → ℤ) :
    chi q B (r+s) = chi q B r * chi q B s *
      Complex.exp (π * Complex.I * q * (⟪point b s, point b r⟫_ℂ).im) := by
  have hskew : ∀ i j, B j i = -B i j := by
    intro i j
    have he : (B j i : ℝ) = -(B i j : ℝ) := by
      rw [← hB, ← hB]
      exact inner_im_symm (𝕜 := ℂ) _ _
    exact_mod_cast he
  rw [chi_add q hskew, pairing_im hB, Complex.ofReal_intCast]

def multiplier (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (r : ι → ℤ) (z : E) : ℂ :=
  chi q B r * Complex.exp (π * (q : ℂ) * (⟪point b r, z⟫_ℂ + (‖point b r‖ : ℂ)^2 / 2))

private theorem norm_sum (u v : E) :
    ‖u + v‖^2 = ‖v‖^2 + 2 * (⟪v, u⟫_ℂ).re + ‖u‖^2 := by
  rw [add_comm]
  exact norm_add_sq (𝕜 := ℂ) v u

private theorem exponent_identity (q : ℕ) (z u v : E) :
    π * Complex.I * q * (⟪v, u⟫_ℂ).im +
      π * (q : ℂ) * (⟪u + v, z⟫_ℂ + (‖u + v‖ : ℂ)^2 / 2) =
    π * (q : ℂ) * (⟪u, z⟫_ℂ + (‖u‖ : ℂ)^2 / 2) +
      π * (q : ℂ) * (⟪v, z + u⟫_ℂ + (‖v‖ : ℂ)^2 / 2) := by
  rw [inner_add_left, inner_add_right, ← Complex.ofReal_pow, norm_sum]
  push_cast
  have he := Complex.re_add_im (⟪v, u⟫_ℂ)
  linear_combination ((π : ℂ) * q) * he

/-- The multiplier for a translation by r+s is exactly the product of
the two successive multipliers, with the second evaluated at the shifted point. -/
theorem multiplier_add (q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (r s : ι → ℤ) (z : E) :
    multiplier q b B (r+s) z =
      multiplier q b B r z * multiplier q b B s (z + point b r) := by
  simp only [multiplier, point_add, chi_add_im q hB]
  rw [mul_assoc (chi q B r * chi q B s), ← Complex.exp_add, exponent_identity,
    Complex.exp_add]
  ring

theorem norm_multiplier (q : ℕ) (b : ι → E) (B : ι → ι → ℤ)
    (r : ι → ℤ) (z : E) :
    ‖multiplier q b B r z‖ ^ 2 =
      Real.exp (π * q * (‖z + point b r‖ ^ 2 - ‖z‖ ^ 2)) := by
  rw [multiplier, norm_mul, norm_chi, one_mul, Complex.norm_exp, ← Real.exp_nat_mul,
    norm_sum]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

/-- Each translation preserves the weighted squared norm of every section
with the given automorphy law. -/
theorem density_periodic (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (f : E → ℂ)
    (hf : ∀ r z, f (z + point b r) = multiplier q b B r z * f z) (r : ι → ℤ) :
    Function.Periodic (fun z => ‖f z‖^2 * Real.exp (-π * q * ‖z‖^2)) (point b r) := by
  intro z
  dsimp
  rw [hf, norm_mul, mul_pow, norm_multiplier, mul_comm (Real.exp _),
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

end

end SedenionicHopf.PolarizedMultiplier
