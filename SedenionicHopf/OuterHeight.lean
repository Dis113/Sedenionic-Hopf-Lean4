import SedenionicHopf.OuterWindow

/-!
# The clipped height in Lemma 20.18
-/

namespace SedenionicHopf.OuterHeight

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The definition includes zero input and avoids taking a logarithm at zero. -/
def height (b u : ℝ) : ℝ := Real.log (max 1 (u / b^40))

variable {b u p : ℝ}

theorem nonneg (b u : ℝ) : 0 ≤ height b u := Real.log_nonneg (le_max_left _ _)

/-- A uniform estimate independent of p. Only four powers are reserved
for the integrable remainder in the plane. -/
theorem moment (hb : 1 ≤ b) (hu : 0 ≤ u) (hp : 1 ≤ p)
    {k q : ℕ} (hk : k ≤ 36) (hq : 0 < q) :
    b ^ k * height b u ^ q ≤ q.factorial * ((b ^ 4)⁻¹ * u ^ p) := by
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rcases le_or_gt (u / b ^ 40) 1 with h | h
  · rw [height,max_eq_left h,Real.log_one,zero_pow hq.ne',mul_zero]
    positivity
  have hu' : 1 ≤ u := (one_le_pow₀ hb).trans ((one_lt_div (by positivity)).mp h).le
  have he : height b u ^ q ≤ q.factorial * (u / b^40) := by
    have ht := Real.pow_div_factorial_le_exp (height b u) (nonneg b u) q
    rw [height,max_eq_right h.le,Real.exp_log (by positivity)] at ht
    rw [height,max_eq_right h.le,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht
  calc
    _ ≤ b^36 * (q.factorial * (u / b^40)) :=
      mul_le_mul (pow_le_pow_right₀ hb hk) he (pow_nonneg (nonneg b u) _) (by positivity)
    _ = q.factorial * ((b ^ 4)⁻¹ * u) := by field_simp; ring
    _ ≤ _ := by gcongr; exact Real.self_le_rpow_of_one_le hu' hp

theorem clip (hb : 1 ≤ b) :
    u * Real.exp (-height b u) = min u (b^40) := by
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rw [Real.exp_neg,height,Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  rcases le_or_gt u (b^40) with h | h
  · rw [min_eq_left h,max_eq_left ((div_le_one (by positivity)).mpr h),inv_one,mul_one]
  have hu' : 0 < u := lt_trans (by positivity) h
  rw [min_eq_right h.le,max_eq_right ((one_le_div (by positivity)).mpr h.le)]
  field_simp

theorem clip_root (hb : 1 ≤ b) (hu : 0 ≤ u) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    u * Real.exp (-height b u) ≤ b^40 * Real.sqrt (u^p) := by
  rw [clip hb]
  rcases le_total u 1 with h | h
  · have hl := Real.rpow_le_rpow_of_exponent_ge' hu h (zero_le_one.trans hp) hp'
    rw [Real.rpow_two] at hl
    exact (min_le_left _ _).trans ((Real.le_sqrt hu (by positivity) |>.mpr hl).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)))
  · have h1 := h.trans (Real.self_le_rpow_of_one_le h hp)
    exact (min_le_right _ _).trans (le_mul_of_one_le_right (one_le_pow₀ hb |>.trans'
      zero_le_one) (by simpa using Real.sqrt_le_sqrt h1))

/-- Lipschitz estimate up to the boundary, including purely imaginary inputs. -/
theorem contract {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖Complex.exp (-2 * z) - Complex.exp (-2 * w)‖ ≤ 2 * ‖z - w‖ := by
  have hs : Convex ℝ {u : ℂ | u.re ≤ 0} := convex_halfSpace_le Complex.reCLM.isLinear 0
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => (Complex.norm_exp u).trans_le (Real.exp_le_one_iff.mpr hu))
    (show -2 * w ∈ {u : ℂ | u.re ≤ 0} by simp [hw])
    (show -2 * z ∈ {u : ℂ | u.re ≤ 0} by simp [hz])
  rw [← mul_sub, norm_mul, norm_neg, Complex.norm_ofNat,one_mul] at h
  exact h

end
end SedenionicHopf.OuterHeight
