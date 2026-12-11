import SedenionicHopf.TubeCross
import SedenionicHopf.TubeMass

/-!
# Shifted tube intersection in arbitrary complex dimension

Half the available decay controls the output displacement. The other
half is integrated on a translated tube of length R/H.
-/

namespace SedenionicHopf.TubeOverlap

open MeasureTheory Filter EuclideanWirtinger Tube TubeMass
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R H r l : ℝ} {θ φ : Source n}

def cost (n : ℕ) := (12*19 : ℝ)^(2*n+2) * mass n

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := mul_nonneg (by positivity) (mass_nonneg n)

private theorem allocate {A B C D : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hc : 0 < C) (hd : 0 < D) (hw : C ≤ 12*(A*B)) (hs : D ≤ 19*(A*B)) (n : ℕ) :
    (A^order n)⁻¹ * (B^order n)⁻¹ ≤
      (12*19 : ℝ)^(2*n+2) * (C^(2*n+2))⁻¹ * (D^(2*n+2))⁻¹ := by
  have hp := zero_lt_one.trans_le ha
  have hq := zero_lt_one.trans_le hb
  have hu := one_le_mul_of_one_le_of_one_le ha hb
  have he : C*D ≤ (12*19)*(A*B)^2 :=
    (mul_le_mul hw hs hd.le (by positivity)).trans_eq (by ring)
  rw [← mul_inv,← mul_pow,mul_assoc,← mul_inv,← mul_pow,← div_eq_mul_inv,
    inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by unfold order; omega)) (by positivity)

/-- The chord is comparable to the angle in each sector. No lower
bound on the distance of the two directions is required. -/
theorem intersect34 (hR : 1 ≤ R) (hH : 1 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (ha : H ≤ 1+R*‖θ-φ‖) (hb : 1+R*‖θ-φ‖ ≤ 2*H) (y : Source n) :
    (∫ x, tube R θ x * tube R φ (y + shift r l θ - shift r l φ - x)) ≤
      cost n * major R H θ y := by
  let Y := y + shift r l θ - shift r l φ
  let W := weight R H θ y
  let D := (R⁻¹ * R⁻¹) * ((12*19 : ℝ)^(2*n+2) * (W^(2*n+2))⁻¹)
  let f := fun x => (weight (R/H) 1 θ x ^ (2*n+2))⁻¹
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hH
  have hw : 0 < W := zero_lt_one.trans_le (one_le hR hH θ y)
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨z,hz⟩ := TubeCross.short hR hH hθ hφ hclose ha Y
  obtain ⟨hi,ht⟩ := decay_bound (div_pos hp hq) zero_lt_one hθ
  have hle (x) : tube R θ x * tube R φ (Y-x) ≤ D * f (x-z) := by
    have ht := TubeGeometry.widen hR hH hr hr' hl hθ hφ hclose hb x (Y-x)
    rw [show x+(Y-x)-(shift r l θ-shift r l φ) = y by unfold Y; abel] at ht
    have hu : 0 < weight (R/H) 1 θ (x-z) := by unfold weight; positivity
    rw [tube,tube,mul_mul_mul_comm]
    unfold D f
    rw [mul_assoc (R⁻¹ * R⁻¹)]
    exact mul_le_mul_of_nonneg_left (allocate (one_le hR le_rfl θ x)
      (one_le hR le_rfl φ (Y-x)) hw hu ht (hz x) n) (by positivity)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg
    (tube_nonneg hR θ x) (tube_nonneg hR φ (Y-x))) ((hi.comp_sub_right z).const_mul D)
    (Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul,integral_sub_right_eq_self f]
  refine (mul_le_mul_of_nonneg_left ht hd).trans_eq ?_
  unfold D W cost major
  rw [one_pow,one_mul,div_one]
  field_simp
  ring

end
end SedenionicHopf.TubeOverlap
