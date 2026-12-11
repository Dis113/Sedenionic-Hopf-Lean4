import SedenionicHopf.OuterHeight

/-!
# Weighted logarithmic moments (hy34)
-/

namespace SedenionicHopf.OuterLog

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def power (p A : ℝ) (f : Source 1 → ℂ) (x : Source 1) : ℝ := (‖f x‖ / A)^p

def H (R A : ℝ) (f : Source 1 → ℂ) (t : Source 1 × Source 1) : ℝ :=
  height (bracket R t.1 t.2) (‖f t.2‖ / A)

variable {R A p : ℝ} {f : Source 1 → ℂ}

theorem measurable (R A : ℝ) (hf : Measurable f) : Measurable (H R A f) := by
  unfold H height bracket
  fun_prop

theorem power_nonneg (hA : 0 < A) (p : ℝ) (f : Source 1 → ℂ) (x : Source 1) :
    0 ≤ power p A f x := by unfold power; positivity

theorem power_integral (hA : 0 < A) (hi : Integrable fun x => ‖f x‖ ^ p) :
    Integrable (power p A f) ∧ (∫ x, power p A f x) = (∫ x, ‖f x‖ ^ p) / A ^ p := by
  unfold power
  simp only [Real.div_rpow (norm_nonneg _) hA.le]
  exact ⟨hi.div_const _,integral_div _ _⟩

/-- For every center, H belongs to all positive integral Lᵠ classes. -/
theorem slice (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p)
    (hf : Measurable f) (hi : Integrable (power p A f)) {q : ℕ} (hq : 0 < q)
    (y : Source 1) : Integrable fun x => H R A f (y,x) ^ q := by
  have hm := (measurable R A hf).comp (measurable_const (a := y) |>.prodMk measurable_id)
  refine (hi.const_mul (q.factorial : ℝ)).mono' (hm.pow_const q).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hb := one hR y x
  have ht := moment hb (div_nonneg (norm_nonneg (f x)) hA.le) hp (Nat.zero_le _) hq
  rw [pow_zero,one_mul] at ht
  rw [H,Real.norm_of_nonneg (pow_nonneg (nonneg _ _) _)]
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (power_nonneg hA p f x) (inv_le_one_of_one_le₀ (one_le_pow₀ hb))) (by positivity))

/-- Equation (hy34), including q = 2,4 and every k up to 36.
The only constant is q! times the mass of the fixed inverse fourth power. -/
theorem hy34 (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p)
    (hf : Measurable f) (hi : Integrable (power p A f))
    {k q : ℕ} (hk : k ≤ 36) (hq : 0 < q) :
    Integrable (fun t => bracket R t.1 t.2 ^ k * H R A f t ^ q) (plane R) ∧
    (∫ t, bracket R t.1 t.2 ^ k * H R A f t ^ q ∂plane R) ≤
      q.factorial * (mass * ∫ x, power p A f x) := by
  obtain ⟨hw,he⟩ := weighted hR hi
  have hle (t : Source 1 × Source 1) :
      bracket R t.1 t.2 ^ k * H R A f t ^ q ≤
        q.factorial * ((bracket R t.1 t.2 ^ 4)⁻¹ * power p A f t.2) :=
    moment (one hR _ _) (div_nonneg (norm_nonneg _) hA.le) hp hk hq
  have hs : Measurable fun t : Source 1 × Source 1 =>
      bracket R t.1 t.2 ^ k * H R A f t ^ q := by
    have hm := measurable R A hf
    unfold bracket
    fun_prop
  have hu := hw.const_mul (q.factorial : ℝ)
  have h := hu.mono' hs.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [H,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one hR _ _)) _)
      (pow_nonneg (nonneg _ _) _))]
    exact hle t)
  refine ⟨h,(integral_mono h hu hle).trans_eq ?_⟩
  rw [integral_const_mul,he]

end
end SedenionicHopf.OuterLog
