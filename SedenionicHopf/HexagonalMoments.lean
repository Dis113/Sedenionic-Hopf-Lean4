import SedenionicHopf.HexagonalTail

/-!
# Differentiation of the hexagonal Fourier series

The joint real Fréchet derivative can be taken at arbitrary order, with
arbitrary real-linear phases. Combining the three second moments inserts
the exact hexagonal quadratic form in the summand.
-/

namespace SedenionicHopf.HexagonalMoments

open Real SedenionicHopf.HexagonalShell SedenionicHopf.HexagonalTail

noncomputable section

def moment (d : ℕ) (a : ℝ) (i j : ℕ) (A B : ℝ) : ℝ :=
  ∑' k, term d a i j A B k

theorem moment_zero_zero (d : ℕ) (a A B : ℝ) :
    moment d a 0 0 A B = series d a A B :=
  tsum_congr (term_zero_zero d a A B)

theorem moment_split (d : ℕ) {a : ℝ} (ha : 0 < a) (i j : ℕ) (A B : ℝ) :
    moment d a i j A B =
      (∑ k ∈ mainShell, term d a i j A B k) + remainder d a i j A B :=
  (summable_term d ha i j A B).sum_add_tsum_compl.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem term_deriv (d : ℕ) (a : ℝ) (i j : ℕ)
    (P Q : E →L[ℝ] ℝ) (k : ℤ × ℤ) (z : E) :
    HasFDerivAt (fun w => term d a i j (P w) (Q w) k)
      (term d a (i+1) j (P z) (Q z) k • P + term d a i (j+1) (P z) (Q z) k • Q) z := by
  have h := (((P.hasFDerivAt.const_mul (k.1 : ℝ)).add
    (Q.hasFDerivAt.const_mul (k.2 : ℝ))).add_const (((i : ℝ) + j) * (π / 2))
      (x := z)).cos.const_mul
        (exp (-a * normSq k) * (k.1 : ℝ)^i * (k.2 : ℝ)^j * (-1 : ℝ)^((d : ℤ) * k.1 * k.2))
  convert h using 1
  ext w
  simp only [term, Nat.cast_add, Nat.cast_one, pow_succ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show (k.1 : ℝ) * P z + k.2 * Q z + ((i : ℝ) + 1 + j) * (π / 2) =
        k.1 * P z + k.2 * Q z + ((i : ℝ) + j) * (π / 2) + π / 2 by ring,
      show (k.1 : ℝ) * P z + k.2 * Q z + ((i : ℝ) + (j + 1)) * (π / 2) =
        k.1 * P z + k.2 * Q z + ((i : ℝ) + j) * (π / 2) + π / 2 by ring, cos_add_pi_div_two]
  ring

/-- Every mixed moment has the expected derivative, without a regularity hypothesis. -/
theorem moment_deriv (d : ℕ) {a : ℝ} (ha : 0 < a) (i j : ℕ)
    (P Q : E →L[ℝ] ℝ) (z : E) :
    HasFDerivAt (fun w => moment d a i j (P w) (Q w))
      (moment d a (i+1) j (P z) (Q z) • P + moment d a i (j+1) (P z) (Q z) • Q) z := by
  have hx := summable_term d ha (i+1) j (P z) (Q z)
  have hy := summable_term d ha i (j+1) (P z) (Q z)
  unfold moment
  rw [← hx.tsum_smul_const P, ← hy.tsum_smul_const Q, ← (hx.smul_const P).tsum_add (hy.smul_const Q)]
  refine hasFDerivAt_tsum (f := fun k w => term d a i j (P w) (Q w) k)
    (f' := fun k w => term d a (i+1) j (P w) (Q w) k • P + term d a i (j+1) (P w) (Q w) k • Q)
    (((summable_weight ha (i+1) j).mul_right ‖P‖).add
      ((summable_weight ha i (j+1)).mul_right ‖Q‖))
    (term_deriv d a i j P Q) ?_ (summable_term d ha i j (P z) (Q z)) z
  intro k w
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smul_le (term d a (i+1) j (P w) (Q w) k) P).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_term_le _ _ _ _ _ _ _) (norm_nonneg _)
  · refine (norm_smul_le (term d a i (j+1) (P w) (Q w) k) Q).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_term_le _ _ _ _ _ _ _) (norm_nonneg _)

private theorem unit_weight_le (a : ℝ) (i j : ℕ)
    {k : ℤ × ℤ} (hk : k ∈ unitShell) : weight a i j k ≤ exp (-a) := by
  have hb : |(k.1 : ℝ)| ≤ 1 ∧ |(k.2 : ℝ)| ≤ 1 := by
    simp only [unitShell, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  rw [weight, normSq_eq_one.mpr hk, Int.cast_one, mul_one]
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) hb.2)).trans ?_
  exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ (abs_nonneg _) hb.1)

theorem moment_le (d : ℕ) {a : ℝ} (ha : 1 ≤ a) (i j : ℕ) (hij : 0 < i + j) (A B : ℝ) :
    |moment d a i j A B| ≤ (6 + tailConst i j) * exp (-a) := by
  have h0 : term d a i j A B (0,0) = 0 := by
    rcases Nat.eq_zero_or_pos i with hi|hi
    · have hj : j ≠ 0 := by omega
      simp [term, hj]
    · simp [term, hi.ne']
  have hs : |∑ k ∈ unitShell, term d a i j A B k| ≤ 6 * exp (-a) := by
    rw [← Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    have hu : unitShell.card = 6 := by decide
    calc
      _ ≤ ∑ _k ∈ unitShell, exp (-a) :=
        Finset.sum_le_sum fun k hk => (norm_term_le _ _ _ _ _ _ _).trans (unit_weight_le a i j hk)
      _ = _ := by simp [hu]
  have hr : exp (-a) ^ 3 ≤ exp (-a) := pow_le_of_le_one (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith)) (by decide)
  rw [moment_split d (zero_lt_one.trans_le ha), mainShell, Finset.sum_insert (by decide),
    h0, zero_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hs ((remainder_le d ha i j A B).trans
    (mul_le_mul_of_nonneg_left hr (tailConst_nonneg i j))))

private theorem second_combination (d : ℕ) (a A B : ℝ) (k : ℤ × ℤ) :
    term d a 2 0 A B k - term d a 1 1 A B k + term d a 0 2 A B k =
      -(normSq k : ℝ) * (exp (-a * normSq k) * mode d A B k) := by
  norm_num [term, mode, normSq, show (2 : ℝ) * (π / 2) = π by ring, cos_add_pi]
  ring

theorem moment_trace_le (d : ℕ) {a : ℝ} (ha : 1 ≤ a) (A B : ℝ) :
    |moment d a 2 0 A B - moment d a 1 1 A B + moment d a 0 2 A B +
        2 * exp (-a) * H d A B| ≤
      (tailConst 2 0 + tailConst 1 1 + tailConst 0 2) * exp (-a) ^ 3 := by
  have hs : (∑ k ∈ mainShell, term d a 2 0 A B k) - (∑ k ∈ mainShell, term d a 1 1 A B k) +
      (∑ k ∈ mainShell, term d a 0 2 A B k) = -(2 * exp (-a) * H d A B) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mainShell,
      Finset.sum_insert (by decide), second_combination, normSq_eq_zero.mpr rfl,
      Int.cast_zero, neg_zero, zero_mul, zero_add]
    calc
      _ = ∑ k ∈ unitShell, -exp (-a) * mode d A B k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [second_combination, normSq_eq_one.mpr hk, Int.cast_one, mul_one]
        ring
      _ = _ := by rw [← Finset.mul_sum, sum_unitShell]; ring
  simp only [moment_split d (zero_lt_one.trans_le ha)]
  rw [show ∀ x y z : ℝ,
      (∑ k ∈ mainShell, term d a 2 0 A B k) + x - ((∑ k ∈ mainShell, term d a 1 1 A B k) + y) +
      ((∑ k ∈ mainShell, term d a 0 2 A B k) + z) + 2 * exp (-a) * H d A B =
      x - y + z by intros; linarith only [hs], add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (remainder_le d ha 2 0 A B) (remainder_le d ha 1 1 A B)))
    (remainder_le d ha 0 2 A B))

theorem series_one_le (d : ℕ) {a : ℝ} (ha : 1 ≤ a) (A B : ℝ) :
    |series d a A B - 1| ≤ (6 + tailConst 0 0) * exp (-a) := by
  have hr : exp (-a) ^ 3 ≤ exp (-a) := pow_le_of_le_one (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith)) (by decide)
  have hH : |2 * exp (-a) * H d A B| ≤ 6 * exp (-a) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * exp (-a))]
    linarith only [mul_le_mul_of_nonneg_left (abs_H_le d A B) (exp_pos (-a)).le]
  rw [show series d a A B - 1 = 2 * exp (-a) * H d A B +
      (series d a A B - (1 + 2 * exp (-a) * H d A B)) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hH ((series_sub_le d ha A B).trans
    (mul_le_mul_of_nonneg_left hr (tailConst_nonneg 0 0))))

end

end SedenionicHopf.HexagonalMoments
