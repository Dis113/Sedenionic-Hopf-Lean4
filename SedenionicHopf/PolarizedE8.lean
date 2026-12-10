import SedenionicHopf.PolarizedE8Basis
import SedenionicHopf.PolarizedSpan

/-!
# Integral polarization and minimum of the E₈ example

Integer calculations on twice the coordinates certify that the imaginary
Gram matrix is integral and that the real Gram matrix is the sum of an
integral matrix and its transpose. Thus every squared length is even.
-/

namespace SedenionicHopf.PolarizedE8

open PolarizedE8Data PolarizedMultiplier
open scoped InnerProductSpace

noncomputable section

private def x (i : Fin 8) (k : Fin 4) : ℤ := mat (k.castAdd 4) i
private def y (i : Fin 8) (k : Fin 4) : ℤ := mat (k.natAdd 4) i

private def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

private theorem sum4_eq (f : Fin 4 → ℤ) : sum4 f = ∑ k, f k := by
  simp [sum4, Fin.sum_univ_succ, add_assoc]

private def gram4 (i j : Fin 8) : ℤ :=
  sum4 fun k => x i k * x j k + y i k * y j k

private def skew4 (i j : Fin 8) : ℤ :=
  sum4 fun k => y i k * x j k - x i k * y j k

private def T (i j : Fin 8) : ℤ :=
  if i < j then gram4 i j / 4 else if i = j then gram4 i j / 8 else 0

/-- Imaginary Gram matrix in the displayed lattice basis. -/
def B (i j : Fin 8) : ℤ := skew4 i j / 4

set_option maxHeartbeats 1000000 in
private theorem gram4_eq : ∀ i j : Fin 8, gram4 i j = 4 * (T i j + T j i) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem skew4_eq : ∀ i j : Fin 8, skew4 i j = 4 * B i j := by
  decide +kernel

private theorem vec_parts (i : Fin 8) (k : Fin 4) :
    (vec i k).re = x i k / 2 ∧ (vec i k).im = y i k / 2 := by
  simp [vec, x, y, Complex.mul_re, Complex.mul_im]

private theorem gram (i j : Fin 8) :
    (⟪vec j, vec i⟫_ℂ).re = (T i j : ℝ) + T j i := by
  have h : 4 * (⟪vec j, vec i⟫_ℂ).re = gram4 i j := by
    rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum, gram4, sum4_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      (vec_parts i k).1, (vec_parts i k).2, (vec_parts j k).1, (vec_parts j k).2]
    push_cast
    ring
  rw [gram4_eq] at h
  push_cast at h
  linarith

theorem vec_integral (i j : Fin 8) :
    (⟪vec j, vec i⟫_ℂ).im = B i j := by
  have h : 4 * (⟪vec j, vec i⟫_ℂ).im = skew4 i j := by
    rw [PiLp.inner_apply, Complex.im_sum, Finset.mul_sum, skew4, sum4_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      (vec_parts i k).1, (vec_parts i k).2, (vec_parts j k).1, (vec_parts j k).2]
    push_cast
    ring
  rw [skew4_eq] at h
  push_cast at h
  linarith

/-- The quadratic form has values in twice the integers. -/
theorem even_length (r : Fin 8 → ℤ) : ∃ m : ℤ, ‖point vec r‖^2 = 2 * (m : ℝ) := by
  refine ⟨∑ i, ∑ j, r i * r j * T i j, ?_⟩
  have he : ‖point vec r‖^2 = (⟪point vec r, point vec r⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [he, point, inner_sum, Complex.re_sum, two_mul]
  simp only [Int.cast_sum, Int.cast_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [map_intCast, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, gram]
  ring

theorem unit_generator : ‖vec 0‖^2 = 2 := by
  have h0 : T 0 0 = 1 := by decide +kernel
  have he : ‖vec 0‖^2 = (⟪vec 0, vec 0⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [he, gram, h0]
  norm_num

open PolarizedE8Basis

theorem integral (i j : Fin 8) : (⟪basis j, basis i⟫_ℂ).im = B i j := by
  rw [coe_basis]
  exact vec_integral i j

theorem minimum (r : Fin 8 → ℤ) (hr : r ≠ 0) : (2 : ℝ) ≤ ‖point basis r‖^2 := by
  have hp := mt (PolarizedSpan.point_eq_zero basis r).mp hr
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hp)
  rw [coe_basis] at hs ⊢
  obtain ⟨m, hm⟩ := even_length r
  have hm0 : (0 : ℝ) < m := by linarith
  have hint : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hint
  linarith only [hm, h1]

theorem minimum_attained :
    ∃ r : Fin 8 → ℤ, r ≠ 0 ∧ ‖point basis r‖^2 = 2 := by
  refine ⟨Pi.single 0 1, ?_, ?_⟩
  · intro h
    have he := congrFun h 0
    simp at he
  · rw [coe_basis]
    simpa [point, Pi.single_apply] using unit_generator

end

end SedenionicHopf.PolarizedE8
