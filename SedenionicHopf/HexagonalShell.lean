import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The first Fourier shell of the hexagonal lattice in Proposition 20.7

The six unit frequencies give a signed trigonometric polynomial. Its sharp
minimum depends on the parity of the degree.
-/

namespace SedenionicHopf.HexagonalShell

open Real

noncomputable section

/-- Squared norm of the frequency indexed by the pair of integers. -/
def normSq (k : ℤ × ℤ) : ℤ := k.1 ^ 2 - k.1 * k.2 + k.2 ^ 2

def unitShell : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

theorem normSq_nonneg (k : ℤ × ℤ) : 0 ≤ normSq k := by
  unfold normSq
  nlinarith [sq_nonneg (k.1 - k.2), sq_nonneg k.1, sq_nonneg k.2]

private theorem small_coordinate (a : ℤ) (ha : 3*a^2 ≤ 8) :
    -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_contra! h
    have : a ≤ -2 := by omega
    nlinarith [sq_nonneg (a + 2)]
  · by_contra! h
    have : 2 ≤ a := by omega
    nlinarith [sq_nonneg (a - 2)]

theorem normSq_ge_three {k : ℤ × ℤ} (h0 : k ≠ (0,0)) (h1 : k ∉ unitShell) :
    3 ≤ normSq k := by
  obtain ⟨p, q⟩ := k
  by_contra! h
  have he : normSq (p, q) ≤ 2 := by omega
  simp only [normSq] at he
  obtain ⟨hp, hp'⟩ := small_coordinate p (by nlinarith [sq_nonneg (p - 2*q)])
  obtain ⟨hq, hq'⟩ := small_coordinate q (by nlinarith [sq_nonneg (q - 2*p)])
  interval_cases p <;> interval_cases q <;> norm_num [unitShell] at h0 h1 he

theorem normSq_eq_one {k : ℤ × ℤ} : normSq k = 1 ↔ k ∈ unitShell := by
  constructor
  · intro h
    by_contra hm
    have h0 : k ≠ (0,0) := by intro hk; rw [hk] at h; norm_num [normSq] at h
    exact (by norm_num : ¬ (3 : ℤ) ≤ 1) (h ▸ normSq_ge_three h0 hm)
  · simp only [unitShell, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num [normSq]

theorem normSq_eq_zero {k : ℤ × ℤ} : normSq k = 0 ↔ k = (0,0) := by
  constructor
  · intro h
    by_contra h0
    have h1 : k ∉ unitShell := by rw [← normSq_eq_one, h]; norm_num
    linarith [normSq_ge_three h0 h1]
  · rintro rfl
    norm_num [normSq]

/-- Real part of the character, including the sign from Poisson summation. -/
def mode (d : ℕ) (A B : ℝ) (k : ℤ × ℤ) : ℝ :=
  (-1 : ℝ)^((d : ℤ)*k.1*k.2) * Real.cos (k.1*A + k.2*B)

theorem abs_mode_le (d : ℕ) (A B : ℝ) (k : ℤ × ℤ) : |mode d A B k| ≤ 1 := by
  rw [mode, abs_mul, ← Real.norm_eq_abs, norm_zpow]
  simp only [norm_neg, norm_one, one_zpow, one_mul]
  exact abs_cos_le_one _

def H (d : ℕ) (A B : ℝ) : ℝ :=
  Real.cos A + Real.cos B + (-1 : ℝ)^d * Real.cos (A + B)

theorem abs_H_le (d : ℕ) (A B : ℝ) : |H d A B| ≤ 3 := by
  unfold H
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith only [abs_add_le (cos A) (cos B), abs_cos_le_one A, abs_cos_le_one B,
    abs_cos_le_one (A+B)]

theorem sum_unitShell (d : ℕ) (A B : ℝ) :
    ∑ k ∈ unitShell, mode d A B k = 2 * H d A B := by
  simp (disch := decide) only [unitShell, Finset.sum_insert, Finset.sum_singleton]
  simp [mode, H]
  ring_nf
  rw [show -A - B = -(A+B) by ring, cos_neg]
  ring

/-- The trigonometric square identity for even degree. -/
theorem even_identity {d : ℕ} (hd : Even d) (A B : ℝ) :
    3 + 2 * H d A B = (1 + cos A + cos B)^2 + (sin A - sin B)^2 := by
  rw [H, hd.neg_one_pow, cos_add]
  nlinarith only [sin_sq_add_cos_sq A, sin_sq_add_cos_sq B]

theorem even_min {d : ℕ} (hd : Even d) (A B : ℝ) :
    -(3 / 2 : ℝ) ≤ H d A B := by
  linarith only [even_identity hd A B, sq_nonneg (1 + cos A + cos B), sq_nonneg (sin A - sin B)]

theorem even_value {d : ℕ} (hd : Even d) :
    H d (2*π/3) (2*π/3) = -(3 / 2 : ℝ) := by
  have h := even_identity hd (2*π/3) (2*π/3)
  rw [sub_self, show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three] at h
  rw [show 2*π/3 = π - π/3 by ring]
  linarith

theorem odd_min {d : ℕ} (hd : Odd d) (A B : ℝ) : -3 ≤ H d A B := by
  rw [H, hd.neg_one_pow]
  linarith only [neg_one_le_cos A, neg_one_le_cos B, cos_le_one (A+B)]

theorem odd_value {d : ℕ} (hd : Odd d) : H d π π = -3 := by
  rw [H, hd.neg_one_pow, ← two_mul π, cos_two_pi, cos_pi]
  norm_num

def t0 : ℝ := Real.sqrt 3 / 2

theorem t0_pos : 0 < t0 := by unfold t0; positivity

def coefficient (d : ℕ) : ℝ :=
  if Even d then 2 * Real.sqrt 3 * π else 4 * Real.sqrt 3 * π

theorem coefficient_pos (d : ℕ) : 0 < coefficient d := by
  unfold coefficient
  split <;> positivity

theorem coefficient_le (d : ℕ) : coefficient d ≤ 4 * Real.sqrt 3 * π := by
  unfold coefficient
  split
  · linarith [show 0 < Real.sqrt 3 * π by positivity]
  · exact le_rfl

private theorem even_coefficient {d : ℕ} (hd : Even d) :
    -(2 * π / t0) * -(3 / 2) = coefficient d := by
  rw [coefficient, if_pos hd, t0]
  field_simp
  linarith only [congrArg (fun x : ℝ => x * π) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]

private theorem odd_coefficient {d : ℕ} (hd : Odd d) :
    -(2 * π / t0) * -3 = coefficient d := by
  rw [coefficient, if_neg (by simpa using hd), t0]
  field_simp
  linarith only [congrArg (fun x : ℝ => x * π) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]

/-- The largest coefficient of the first-order relative energy correction. -/
theorem sharp_le (d : ℕ) (A B : ℝ) :
    -(2 * π / t0) * H d A B ≤ coefficient d := by
  have h : -(2 * π / t0) ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) t0_pos.le)
  rcases Nat.even_or_odd d with hd|hd
  · exact (mul_le_mul_of_nonpos_left (even_min hd A B) h).trans_eq (even_coefficient hd)
  · exact (mul_le_mul_of_nonpos_left (odd_min hd A B) h).trans_eq (odd_coefficient hd)

theorem sharp_attained (d : ℕ) :
    ∃ A B : ℝ, -(2 * π / t0) * H d A B = coefficient d := by
  rcases Nat.even_or_odd d with hd|hd
  · exact ⟨2*π/3, 2*π/3, by rw [even_value hd, even_coefficient hd]⟩
  · exact ⟨π, π, by rw [odd_value hd, odd_coefficient hd]⟩

end

end SedenionicHopf.HexagonalShell
