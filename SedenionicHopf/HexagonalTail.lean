import SedenionicHopf.HexagonalShell
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The hexagonal Fourier series and its differentiated tails in Proposition 20.7

The parameter `a` is the exponent πd/√3 in the hexagonal specialization.
Separate the constant and the six shortest frequencies. For each pair of
orders `i, j` a single summable majorant controls the remaining series,
uniformly in both angles, with the factor exp(-a)³ for a ≥ 1.
-/

namespace SedenionicHopf.HexagonalTail

open Real SedenionicHopf.HexagonalShell

noncomputable section

/-- Absolute Gaussian weights for the mixed derivatives in the two angles. -/
def weight (a : ℝ) (i j : ℕ) (k : ℤ × ℤ) : ℝ :=
  exp (-a * normSq k) * |(k.1 : ℝ)| ^ i * |(k.2 : ℝ)| ^ j

theorem weight_nonneg (a : ℝ) (i j : ℕ) (k : ℤ × ℤ) :
    0 ≤ weight a i j k := by
  unfold weight
  positivity

private theorem summable_axis {a : ℝ} (ha : 0 < a) (i : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ i * exp (-(a / 2) * n ^ 2)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0
    (show 0 < a / (2 * π) by positivity) i).congr ?_
  intro n
  rw [Int.cast_abs]
  congr 2
  field_simp
  ring

theorem summable_weight {a : ℝ} (ha : 0 < a) (i j : ℕ) :
    Summable (weight a i j) := by
  have h := (summable_axis ha i).mul_of_nonneg (summable_axis ha j)
    (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  refine Summable.of_nonneg_of_le (weight_nonneg a i j) (fun k => ?_) h
  have hq : (k.1 : ℝ)^2 + (k.2 : ℝ)^2 ≤ 2 * normSq k := by
    unfold normSq
    push_cast
    nlinarith [sq_nonneg ((k.1 : ℝ) - k.2)]
  calc
    weight a i j k ≤ exp (-(a / 2) * k.1 ^ 2 + -(a / 2) * k.2 ^ 2) *
        |(k.1 : ℝ)| ^ i * |(k.2 : ℝ)| ^ j := by
      unfold weight
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hq ha.le]
    _ = _ := by rw [exp_add]; ring

/-- The real signed Fourier series after specialization to the hexagonal lattice. -/
def series (d : ℕ) (a A B : ℝ) : ℝ :=
  ∑' k, exp (-a * normSq k) * mode d A B k

/-- Differentiating a cosine `i + j` times shifts its phase by `(i+j)π/2`. -/
def term (d : ℕ) (a : ℝ) (i j : ℕ) (A B : ℝ) (k : ℤ × ℤ) : ℝ :=
  exp (-a * normSq k) * (k.1 : ℝ) ^ i * (k.2 : ℝ) ^ j *
    (-1 : ℝ) ^ ((d : ℤ) * k.1 * k.2) *
    cos (k.1 * A + k.2 * B + ((i : ℝ) + j) * (π / 2))

theorem term_zero_zero (d : ℕ) (a A B : ℝ) (k : ℤ × ℤ) :
    term d a 0 0 A B k = exp (-a * normSq k) * mode d A B k := by
  simp [term, mode, mul_assoc]

theorem norm_term_le (d : ℕ) (a : ℝ) (i j : ℕ) (A B : ℝ) (k : ℤ × ℤ) :
    ‖term d a i j A B k‖ ≤ weight a i j k := by
  simp only [term, norm_mul, norm_pow, norm_zpow, norm_neg, norm_one,
    one_zpow, mul_one, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (weight_nonneg a i j k) (abs_cos_le_one _)

theorem summable_term (d : ℕ) {a : ℝ} (ha : 0 < a) (i j : ℕ) (A B : ℝ) :
    Summable (term d a i j A B) :=
  (summable_weight ha i j).of_norm_bounded _ (norm_term_le d a i j A B)

theorem summable_series (d : ℕ) {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    Summable (fun k => exp (-a * normSq k) * mode d A B k) := by
  exact (summable_term d ha 0 0 A B).congr (term_zero_zero d a A B)

/-- The zero frequency and the first shell. -/
def mainShell : Finset (ℤ × ℤ) := insert (0,0) unitShell

private theorem tail_gap {k : ℤ × ℤ} (hk : k ∉ mainShell) :
    (3 : ℝ) ≤ normSq k := by
  simp only [mainShell, Finset.mem_insert, not_or] at hk
  exact_mod_cast normSq_ge_three hk.1 hk.2

theorem sum_mainShell (d : ℕ) (a A B : ℝ) :
    ∑ k ∈ mainShell, term d a 0 0 A B k = 1 + 2 * exp (-a) * H d A B := by
  have h0 : (0, 0) ∉ unitShell := by decide
  rw [mainShell, Finset.sum_insert h0, term_zero_zero]
  have h₁ : ∑ k ∈ unitShell, term d a 0 0 A B k =
      exp (-a) * ∑ k ∈ unitShell, mode d A B k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [term_zero_zero, normSq_eq_one.mpr hk, Int.cast_one, mul_one]
  rw [h₁, sum_unitShell]
  simp [mode, normSq]
  ring

/-- Mixed derivative series after removing all seven main terms. -/
def remainder (d : ℕ) (a : ℝ) (i j : ℕ) (A B : ℝ) : ℝ :=
  ∑' k : ↥(↑mainShell : Set (ℤ × ℤ))ᶜ, term d a i j A B k

theorem remainder_zero_zero (d : ℕ) {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    remainder d a 0 0 A B = series d a A B - (1 + 2 * exp (-a) * H d A B) := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, ← sum_mainShell, remainder,
    (summable_term d ha 0 0 A B).sum_add_tsum_compl]
  exact tsum_congr (term_zero_zero d a A B)

/-- Uniform in the angles and the degree. -/
def tailConst (i j : ℕ) : ℝ := (∑' k, weight 1 i j k) * exp 3

theorem tailConst_nonneg (i j : ℕ) : 0 ≤ tailConst i j :=
  mul_nonneg (tsum_nonneg (weight_nonneg 1 i j)) (exp_pos 3).le

theorem tail_weight_le {a : ℝ} (ha : 1 ≤ a) (i j : ℕ) {k : ℤ × ℤ} (hk : k ∉ mainShell) :
    weight a i j k ≤ weight 1 i j k * (exp 3 * exp (-a) ^ 3) := by
  have he : exp (-a * normSq k) ≤ exp (-1 * normSq k) * (exp 3 * exp (-a) ^ 3) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (tail_gap hk))]
  unfold weight
  calc
    _ ≤ exp (-1 * normSq k) * (exp 3 * exp (-a) ^ 3) *
        |(k.1 : ℝ)| ^ i * |(k.2 : ℝ)| ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ = _ := by ring

private theorem abs_subseries_le {ι : Type*} (T : Set ι) {f w : ι → ℝ} (hf : Summable f)
    (hw : Summable w) (hw0 : ∀ k, 0 ≤ w k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ∈ T, ‖f k‖ ≤ w k * C) :
    |∑' k : T, f k| ≤ (∑' k, w k) * C := by
  have hs := (hf.subtype T).norm
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun k : T => h k.val k.property) ((hw.mul_right C).subtype T)).trans ?_
  refine ((hw.mul_right C).tsum_subtype_le _ T (fun k => mul_nonneg (hw0 k) hC)).trans ?_
  rw [hw.tsum_mul_right]


theorem remainder_le (d : ℕ) {a : ℝ} (ha : 1 ≤ a) (i j : ℕ) (A B : ℝ) :
    |remainder d a i j A B| ≤ tailConst i j * exp (-a) ^ 3 := by
  rw [tailConst, mul_assoc]
  apply abs_subseries_le _ (summable_term d (zero_lt_one.trans_le ha) i j A B)
    (summable_weight zero_lt_one i j) (weight_nonneg 1 i j) (by positivity)
  exact fun k hk => (norm_term_le d a i j A B k).trans (tail_weight_le ha i j hk)

theorem series_sub_le (d : ℕ) {a : ℝ} (ha : 1 ≤ a) (A B : ℝ) :
    |series d a A B - (1 + 2 * exp (-a) * H d A B)| ≤ tailConst 0 0 * exp (-a) ^ 3 := by
  rw [← remainder_zero_zero d (zero_lt_one.trans_le ha)]
  exact remainder_le d ha 0 0 A B


end
end SedenionicHopf.HexagonalTail
