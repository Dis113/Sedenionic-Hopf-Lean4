import SedenionicHopf.PacketChart
import SedenionicHopf.PacketTubeLine

/-!
# The mass of the tube kernels

Each rescaled tube is dominated by a product of two integrable
one-dimensional profiles in its own orthogonal coordinates.
-/

namespace SedenionicHopf.PacketTube

open MeasureTheory Metric Filter EuclideanWirtinger Packet PacketTubeLine
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R H : ℝ} {θ : Source 1}

/-- A common mass bound for all long and transverse scales. -/
def mass : ℝ := (∫ x, decay x)^2

theorem mass_nonneg : 0 ≤ mass := sq_nonneg _

/-- A wider tube accounting for the relative angle of two packets. -/
def major (R H : ℝ) (θ x : Source 1) : ℝ := (R*H)⁻¹ * (weight R H θ x ^ 4)⁻¹

theorem one_le (hR : 1 ≤ R) (hH : 1 ≤ H) (θ x : Source 1) :
    1 ≤ weight R H θ x := by
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  unfold weight
  have ha : 0 ≤ |⟪x,θ⟫|/R := by positivity
  exact (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right (by positivity))

theorem major_nonneg (hR : 1 ≤ R) (hH : 1 ≤ H) (θ x : Source 1) :
    0 ≤ major R H θ x := by
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  unfold major
  have := zero_lt_one.trans_le (one_le hR hH θ x)
  positivity

theorem continuous_major (hR : 1 ≤ R) (hH : 1 ≤ H) (θ : Source 1) :
    Continuous (major R H θ) := by
  unfold major
  refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
  · unfold weight
    fun_prop
  · exact fun x => pow_ne_zero _ (zero_lt_one.trans_le (one_le hR hH θ x)).ne'

private theorem product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1+a+b)^4)⁻¹ ≤ ((1+a)^2)⁻¹ * ((1+b)^2)⁻¹ := by
  rw [← mul_inv, show (1+a+b)^4 = (1+a+b)^2 * (1+a+b)^2 by ring]
  refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hb) 2)
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_add_of_nonneg_right ha) le_rfl) 2)
    (by positivity) (by positivity)

/-- The mass bound does not depend on the two widths. -/
theorem major_bound (hR : 1 ≤ R) (hH : 1 ≤ H) (hθ : ‖θ‖ = 1) :
    Integrable (major R H θ) ∧ (∫ x, major R H θ x) ≤ mass := by
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have hemb : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  obtain ⟨hi,he⟩ := shear (inv_ne_zero hr.ne') (inv_ne_zero hh.ne') (fun _ => 0) continuous_const
  let f (z : ℝ × ℝ) := decay (R⁻¹*z.1+0) * decay (H⁻¹*z.2)
  have h (z : ℝ × ℝ) : major R H θ (A z) ≤ (R*H)⁻¹ * f z := by
    have ho : ⟪J θ, θ⟫ = 0 := (real_inner_comm θ _).trans
      ((ComplexStructure.canonical 1).inner_self_J θ)
    have hv : ⟪θ,J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
    have hu : ⟪J θ,J θ⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,J,ComplexStructure.norm_J,hθ,one_pow]
    have ht : ⟪θ,θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
    unfold major weight f decay
    rw [ha, inner_add_left, inner_add_left]
    simp only [real_inner_smul_left, ho, hv, hu, ht, mul_one, mul_zero, zero_add, add_zero,
      show R⁻¹ * z.1 = z.1/R by rw [inv_mul_eq_div],
      show H⁻¹ * z.2 = z.2/H by rw [inv_mul_eq_div], abs_div, abs_of_pos hr, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (product (by positivity) (by positivity)) (by positivity)
  have hi' : Integrable (major R H θ ∘ A) := by
    refine (hi.const_mul ((R*H)⁻¹)).mono'
      ((continuous_major hR hH θ).comp A.toContinuousLinearEquiv.continuous).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Function.comp_apply, Real.norm_of_nonneg (major_nonneg hR hH θ _)]
    exact h z
  refine ⟨(hm.integrable_comp_emb hemb).mp hi',?_⟩
  rw [← hm.integral_comp hemb]
  refine (integral_mono hi' (hi.const_mul ((R*H)⁻¹)) h).trans_eq ?_
  rw [integral_const_mul,he,abs_inv,abs_inv,inv_inv,inv_inv, abs_of_pos hr, abs_of_pos hh]
  rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hr hh).ne', one_mul, mass]

theorem continuous_tube (hR : 1 ≤ R) (θ : Source 1) : Continuous (tube R θ) := by
  unfold tube
  refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
  · unfold weight
    fun_prop
  · intro x
    exact pow_ne_zero _ (zero_lt_one.trans_le (one_le hR le_rfl θ x)).ne'

theorem tube_nonneg (hR : 1 ≤ R) (θ x : Source 1) : 0 ≤ tube R θ x := by
  have hr := zero_lt_one.trans_le hR
  unfold tube
  positivity

theorem tube_le (hR : 1 ≤ R) (θ x : Source 1) : tube R θ x ≤ 1 := by
  unfold tube
  refine (mul_le_of_le_one_right (inv_nonneg.mpr (zero_le_one.trans hR)) ?_).trans
    (inv_le_one_of_one_le₀ hR)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le hR le_rfl θ x))

theorem bound (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) :
    Integrable (tube R θ) ∧ (∫ x, tube R θ x) ≤ mass := by
  have hr := zero_lt_one.trans_le hR
  have hc := continuous_tube hR θ
  obtain ⟨hi,hm⟩ := major_bound hR le_rfl hθ
  have hle (x) : tube R θ x ≤ major R 1 θ x := by
    rw [tube,major,mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hw := one_le hR le_rfl θ x
    have := zero_lt_one.trans_le hw
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hw (by decide))
  have ht : Integrable (tube R θ) := by
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (tube_nonneg hR θ x)]
    exact hle x
  exact ⟨ht,(integral_mono ht hi hle).trans hm⟩

end
end SedenionicHopf.PacketTube
