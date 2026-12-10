import SedenionicHopf.PolarizedLeechData
import SedenionicHopf.PolarizedMultiplier

/-!
# Arithmetic of the 24-dimensional example in Proposition 20.6

Both checks on the integer matrix are reduced by the Lean kernel. The
real Gram matrix has entries divisible by eight and even diagonal after
scaling, and the imaginary pairing of each pair of generators is integral.
-/

namespace SedenionicHopf.PolarizedLeechGram

open PolarizedLeechData
open scoped InnerProductSpace

noncomputable section

private def gram (i j : Fin 24) : ℤ := ∑ k, mat k i * mat k j

private def T (i j : Fin 24) : ℤ :=
  if i < j then gram i j / 8 else if i = j then gram i j / 16 else 0

private def x (i : Fin 24) (k : Fin 12) := mat (k.castAdd 12) i

private def y (i : Fin 24) (k : Fin 12) := mat (k.natAdd 12) i

private def skew (i j : Fin 24) : ℤ :=
  ∑ k, (y i k * x j k - x i k * y j k)

def B (i j : Fin 24) : ℤ := skew i j / 8

set_option maxHeartbeats 2000000 in
private theorem gram_eq : ∀ i j : Fin 24, gram i j = 8 * (T i j + T j i) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem skew_eq : ∀ i j : Fin 24, skew i j = 8 * B i j := by
  decide +kernel

private theorem expand (r : Fin 24 → ℤ) :
    ∑ i, (coord r i)^2 = ∑ j, ∑ k, r j * r k * gram j k := by
  simp only [coord, pow_two, gram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Division of the coordinates by √8 leaves an even integral norm form. -/
theorem evenness (r : Fin 24 → ℤ) : 16 ∣ ∑ i, (coord r i)^2 := by
  refine ⟨∑ i, ∑ j, r i * r j * T i j, ?_⟩
  rw [expand, show (16 : ℤ) = 8 + 8 by norm_num, add_mul]
  conv_rhs => rhs; arg 2; rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gram_eq]
  ring

private theorem vec_parts (i : Fin 24) (k : Fin 12) :
    (vec i k).re = x i k / Real.sqrt 8 ∧ (vec i k).im = y i k / Real.sqrt 8 := by
  simp [vec, x, y, Complex.mul_re, Complex.mul_im]

/-- Polarization integrality for the complex coordinate pairing. -/
theorem integral (i j : Fin 24) : (⟪vec j, vec i⟫_ℂ).im = B i j := by
  have h : 8 * (⟪vec j, vec i⟫_ℂ).im = skew i j := by
    rw [PiLp.inner_apply, Complex.im_sum, Finset.mul_sum, skew, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      (vec_parts i k).1, (vec_parts i k).2, (vec_parts j k).1, (vec_parts j k).2]
    push_cast
    field_simp
    ring
  rw [skew_eq] at h
  push_cast at h
  linarith

private theorem real_gram (i j : Fin 24) :
    8 * (⟪vec j, vec i⟫_ℂ).re = gram i j := by
  rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum, gram,
    Fin.sum_univ_add (a := 12) (b := 12), ← Finset.sum_add_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    (vec_parts i k).1, (vec_parts i k).2, (vec_parts j k).1, (vec_parts j k).2]
  unfold x y
  push_cast
  field_simp

/-- Recover the integer squared sum from the metric on the complex source. -/
theorem scaled_norm (r : Fin 24 → ℤ) :
    8 * ‖PolarizedMultiplier.point vec r‖^2 = ((∑ i, (coord r i)^2 : ℤ) : ℝ) := by
  have he : ‖PolarizedMultiplier.point vec r‖^2 =
      (⟪PolarizedMultiplier.point vec r, PolarizedMultiplier.point vec r⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [he, PolarizedMultiplier.point, inner_sum, Complex.re_sum, Finset.mul_sum,
    expand, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, Complex.re_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [map_intCast, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Int.cast_mul, ← real_gram]
  ring

/-- The shifted all-ones column realizes squared length four. -/
theorem length_four : ∃ r : Fin 24 → ℤ, r ≠ 0 ∧ ‖PolarizedMultiplier.point vec r‖^2 = 4 := by
  let r : Fin 24 → ℤ := Pi.single 0 1
  refine ⟨r, ?_, ?_⟩
  · intro h
    have he := congrFun h 0
    simp [r] at he
  · have h : ∑ i, (coord r i)^2 = 32 := by
      have he (i) : coord r i = mat i 0 := by simp [coord, r, Pi.single_apply]
      simp_rw [he]
      decide +kernel
    have he := scaled_norm r
    rw [h] at he
    norm_num at he
    linarith

end

end SedenionicHopf.PolarizedLeechGram
