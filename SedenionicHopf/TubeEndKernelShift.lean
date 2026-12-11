import SedenionicHopf.TubeMass

/-!
# Translation and convolution of a single packet tube

An additive estimate for the longitudinal and transverse weights controls both unit
translations and the self-convolution, retaining the full exponent in every dimension.
-/

namespace SedenionicHopf.TubeEndKernelShift

open MeasureTheory Filter EuclideanWirtinger Tube TubeMass HopfCapChart
open scoped Real RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ} {θ : Source n}

private theorem triangle (hR : 1 ≤ R) (θ x z : Source n) :
    weight R 1 θ x ≤ weight R 1 θ z + weight R 1 θ (x-z) - 1 := by
  have h (u : Source n) : |⟪x,u⟫| ≤ |⟪z,u⟫| + |⟪x-z,u⟫| := by
    simpa only [← inner_add_left, sub_add_cancel, add_comm |⟪x-z,u⟫|] using
      abs_add_le ⟪x-z,u⟫ ⟪z,u⟫
  have hr := zero_lt_one.trans_le hR
  have ha := div_le_div_of_nonneg_right (h θ) hr.le
  rw [add_div] at ha
  simp only [weight, div_one]
  have he : transverse θ x = transverse θ z + transverse θ (x-z) := by
    simp only [transverse, inner_sub_left, sub_smul]
    abel
  have ht := norm_add_le (transverse θ z) (transverse θ (x-z))
  rw [← he] at ht
  linarith only [ha,ht]

private theorem compare (hR : 1 ≤ R) {C : ℝ} (x y : Source n)
    (h : weight R 1 θ y ≤ C * weight R 1 θ x) :
    tube R θ x ≤ C^(Tube.order n) * tube R θ y := by
  have hr := zero_lt_one.trans_le hR
  have hx := zero_lt_one.trans_le (one_le hR le_rfl θ x)
  have hy := zero_lt_one.trans_le (one_le hR le_rfl θ y)
  rw [tube, tube, mul_left_comm (C^(Tube.order n))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy (Tube.order n)), inv_mul_le_iff₀' (pow_pos hx (Tube.order n)),
    ← mul_pow]
  exact pow_le_pow_left₀ hy.le h _

/-- A translation by at most one costs a fixed factor in every direction. -/
theorem shifted (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (x y : Source n) (h : ‖x-y‖ ≤ 1) :
    tube R θ x ≤ 3^(Tube.order n) * tube R θ y := by
  have hb (u : Source n) (hu : ‖u‖ = 1) : |⟪y-x,u⟫| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, mul_one, norm_sub_rev]
    exact h
  have hs : weight R 1 θ (y-x) ≤ 3 := by
    have hj : ‖transverse θ (y-x)‖ ≤ 1 :=
      (transverse_bound hθ _).trans ((norm_sub_rev y x).trans_le h)
    have ha := (div_le_self (abs_nonneg ⟪y-x,θ⟫) hR).trans (hb θ hθ)
    rw [weight, div_one]
    linarith only [ha,hj]
  apply compare hR (C := 3) x y
  linarith only [hs, triangle hR θ y x, one_le hR le_rfl θ x]

private theorem pointwise (hR : 1 ≤ R) (θ x z : Source n) :
    tube R θ z * tube R θ (x-z) ≤
      (2^(Tube.order n) * tube R θ x) * (tube R θ z + tube R θ (x-z)) := by
  have hz := tube_nonneg hR θ z
  have hw := tube_nonneg hR θ (x-z)
  have hp : 0 ≤ 2^(Tube.order n) * tube R θ x := mul_nonneg (by positivity) (tube_nonneg hR _ _)
  have ht := triangle hR θ x z
  rcases le_total (weight R 1 θ z) (weight R 1 θ (x-z)) with h|h
  · rw [mul_comm (tube R θ z)]
    exact mul_le_mul (compare hR (θ := θ) (C := 2) (x-z) x (by linarith only [h,ht]))
      (le_add_of_nonneg_right hw) hz hp
  · exact mul_le_mul (compare hR (θ := θ) (C := 2) z x (by linarith only [h,ht]))
      (le_add_of_nonneg_left hz) hw hp

/-- Convolution of two copies of the tube preserves its decay. -/
theorem self (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (x : Source n) :
    (∫ z, tube R θ z * tube R θ (x-z)) ≤ (2^(Tube.order n+1) * mass n) * tube R θ x := by
  obtain ⟨hi,hm⟩ := TubeMass.bound hR hθ
  have hj := hi.comp_sub_left x
  calc
    _ ≤ ∫ z, (2^(Tube.order n) * tube R θ x) * (tube R θ z + tube R θ (x-z)) := by
      exact integral_mono_of_nonneg (Eventually.of_forall fun z =>
        mul_nonneg (tube_nonneg hR _ _) (tube_nonneg hR _ _))
        ((hi.add hj).const_mul _) (Eventually.of_forall (pointwise hR θ x))
    _ ≤ (2^(Tube.order n) * tube R θ x) * (mass n + mass n) := by
      rw [integral_const_mul, integral_add hi hj, integral_sub_left_eq_self (tube R θ) volume x]
      exact mul_le_mul_of_nonneg_left (add_le_add hm hm)
        (mul_nonneg (by positivity) (tube_nonneg hR _ _))
    _ = _ := by rw [pow_succ (2 : ℝ) (Tube.order n)]; ring

end
end SedenionicHopf.TubeEndKernelShift
