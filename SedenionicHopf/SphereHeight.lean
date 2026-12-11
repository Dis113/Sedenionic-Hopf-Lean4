import SedenionicHopf.OuterBudget

/-!
# Logarithmic clipping for Theorem 20.19

The exponent D is free. After multiplication by the k-th power of the
bracket, reserve 4n powers for the integrable weight on the real 2n-space.
-/

namespace SedenionicHopf.SphereHeight

noncomputable section

/-- The logarithm is taken at an argument at least one, even at zero input. -/
def height (D : ℕ) (b u : ℝ) : ℝ := Real.log (max 1 (u / b^D))

theorem nonneg (D : ℕ) (b u : ℝ) : 0 ≤ height D b u := Real.log_nonneg (le_max_left _ _)

theorem moment {D n k q : ℕ} {b u : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u)
    (hk : k + 4*n ≤ D) (hq : 0 < q) :
    b ^ k * height D b u ^ q ≤ q.factorial * ((b ^ (4*n))⁻¹ * u) := by
  have hb' := zero_lt_one.trans_le hb
  rcases le_or_gt (u / b ^ D) 1 with h | h
  · rw [height, max_eq_left h, Real.log_one, zero_pow hq.ne', mul_zero]
    positivity
  have hu' : 0 < u := lt_trans (by positivity) ((one_lt_div (by positivity)).mp h)
  have he : height D b u ^ q ≤ q.factorial * (u / b^D) := by
    have ht := Real.pow_div_factorial_le_exp (height D b u) (nonneg D b u) q
    rw [height, max_eq_right h.le, Real.exp_log (by positivity)] at ht
    rw [height, max_eq_right h.le, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht
  calc
    _ ≤ b^k * (q.factorial * (u / b^D)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ b^k * (q.factorial * (u / b^(k+4*n))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hu (by positivity) (pow_le_pow_right₀ hb hk))
        (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; field_simp; ring

/-- Exact clipping for the edge terms. -/
theorem clip (D : ℕ) {b u : ℝ} (hb : 1 ≤ b) :
    u * Real.exp (-height D b u) = min u (b^D) := by
  have hb' := zero_lt_one.trans_le hb
  rw [Real.exp_neg, height, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  rcases le_or_gt u (b^D) with h | h
  · rw [min_eq_left h, max_eq_left ((div_le_one (by positivity)).mpr h), inv_one, mul_one]
  have hu' : 0 < u := lt_trans (by positivity) h
  rw [min_eq_right h.le, max_eq_right ((one_le_div (by positivity)).mpr h.le)]
  field_simp

/-- The root keeps a square root of the normalized input. -/
theorem clip_root (D : ℕ) {b u : ℝ} (hb : 1 ≤ b) (hu : 0 ≤ u) :
    u * Real.exp (-height D b u) ≤ b^D * Real.sqrt u := by
  rw [clip D hb]
  rcases le_total u 1 with h | h
  · have hs : u ≤ Real.sqrt u := (Real.le_sqrt hu hu).mpr
      (by rw [sq]; exact mul_le_of_le_one_right hu h)
    exact (min_le_left _ _).trans (hs.trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hb)))
  · exact (min_le_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (one_le_pow₀ hb)) (by simpa using Real.sqrt_le_sqrt h))

end
end SedenionicHopf.SphereHeight
