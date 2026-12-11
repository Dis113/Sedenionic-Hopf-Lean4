import SedenionicHopf.Chapter20WeightedCorrelation

/-!
# Pairing the weighted estimates in equation dual33

The factors in the pointwise quadratic estimate have reciprocal
weights after the reflection x ↦ z - x. Both stages of integration
are controlled by explicit integrable functions.
-/

namespace SedenionicHopf.DualPair

open MeasureTheory EuclideanWirtinger Chapter20WeightedCorrelation

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem young (a b R : ℝ) {w : ℝ} (hw : 0 < w) :
    2 * R * (a * b) ≤ a ^ 2 * w⁻¹ + R ^ 2 * (b ^ 2 * w) := by
  apply le_of_mul_le_mul_right _ hw
  rw [add_mul, mul_assoc _ w⁻¹ w, inv_mul_cancel₀ hw.ne']
  nlinarith only [sq_nonneg (a - R * b * w)]

private theorem integrate {n : ℕ} {f : Source n → ℂ} {g : Source n → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hg : Integrable g) (h : ∀ᵐ x, c * ‖f x‖ ≤ g x) :
    c * ‖∫ x, f x‖ ≤ ∫ x, g x := by
  rw [← Real.norm_of_nonneg hc, ← norm_smul, ← integral_smul]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [h] with x hx
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact hx

/-- Pair a weighted correlation and a reflected dual kernel with the
scale R chosen to balance the two squared estimates. -/
theorem bound {n m : ℕ} {R A B : ℝ} (hr : 0 < R) (z : Source n)
    (K L : Source n → Source n → ℂ)
    (hk : Integrable (fun p : Source n × Source n => ‖K p.1 p.2‖ ^ 2) (volume.prod volume))
    (hkc : Continuous (Function.uncurry K))
    (ha : (∫ h, ∫ x, ‖K h x‖ ^ 2 * spatial m R z x h) ≤ A)
    (hl : ∀ h, Integrable (fun y => ‖L h y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)))
    (hli : Integrable (fun h => ∫ y, ‖L h y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)))
    (hb : (∫ h, ∫ y, ‖L h y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)) ≤ B) :
    2 * R * ‖∫ h, ∫ x, K h x * L h (z - x)‖ ≤ A + R ^ 2 * B := by
  let p := fun h x => ‖K h x‖ ^ 2 * spatial m R z x h
  let q := fun h y => ‖L h y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)
  have hp : Integrable (Function.uncurry p) (volume.prod volume) := by
    have hpc : Continuous (Function.uncurry p) := by
      refine (hkc.norm.pow 2).mul ?_
      unfold spatial
      apply Continuous.inv₀ (by fun_prop)
      intro a
      positivity
    refine hk.mono' hpc.aestronglyMeasurable ?_
    filter_upwards with a
    change ‖‖K a.1 a.2‖ ^ 2 * spatial m R z a.2 a.1‖ ≤ _
    unfold spatial
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hpi : Integrable (fun h => ∫ x, p h x) := hp.integral_prod_left
  have hqi : Integrable (fun h => R ^ 2 * ∫ y, q h y) := hli.const_mul _
  refine (integrate (by positivity) (hpi.add hqi) ?_).trans ?_
  · filter_upwards [hp.prod_right_ae] with h hh
    have hi : Integrable (p h) := hh
    have hj : Integrable (fun x => R ^ 2 * q h (z - x)) := ((hl h).comp_sub_left z).const_mul _
    change 2 * R * ‖∫ x, K h x * L h (z - x)‖ ≤ (∫ x, p h x) + R ^ 2 * ∫ y, q h y
    rw [← integral_sub_left_eq_self (q h) volume z, ← integral_const_mul, ← integral_add hi hj]
    refine integrate (by positivity) (hi.add hj) ?_
    filter_upwards with x
    rw [norm_mul]
    exact young _ _ _ (by positivity : 0 < (1 + (‖z - x‖ + ‖h‖) / R) ^ (2*m))
  · change (∫ h, (∫ x, p h x) + R ^ 2 * ∫ y, q h y) ≤ _
    rw [integral_add hpi hqi, integral_const_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

end

end SedenionicHopf.DualPair
