import SedenionicHopf.HopfCapChart
import SedenionicHopf.HopfOverlap

/-!
# Tube kernels and shifted profiles for Theorem 20.19
-/

namespace SedenionicHopf.Tube

open MeasureTheory EuclideanWirtinger HopfCapChart
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R H : ℝ}

abbrev J {n : ℕ} := (ComplexStructure.canonical n).J

def order (n : ℕ) := 4*(2*n)+20

def weight (R H : ℝ) (θ x : Source n) : ℝ :=
  1 + |⟪x,θ⟫|/R + ‖transverse θ x‖/H

def tube (R : ℝ) (θ x : Source n) : ℝ :=
  R⁻¹ * (weight R 1 θ x ^ order n)⁻¹

def center (r l : ℝ) (θ : Source n) := -(r/l) • J θ

def shift (r l : ℝ) (θ : Source n) := (1/2:ℝ) • center r l θ

def profile (R r l : ℝ) (θ x : Source n) := tube R θ (x + shift r l θ)

def major (R H : ℝ) (θ x : Source n) := (R*H)⁻¹ * (weight R H θ x ^ (2*n+2))⁻¹

def tilted (l : ℝ) (h : Source n) (m : Source n → ℂ) (ξ : Source n) : ℂ :=
  m ξ * (Real.exp (π*‖ξ - l • J h‖^2/(2*l)) : ℂ)

def wave (D m : Source n → ℂ) : Source n → ℂ := 𝓕⁻ (fun ξ => m ξ * D ξ)

theorem one_le (hR : 1 ≤ R) (hH : 1 ≤ H) (θ x : Source n) :
    1 ≤ weight R H θ x := by
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hH
  unfold weight
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem major_nonneg (hR : 1 ≤ R) (hH : 1 ≤ H) (θ x : Source n) :
    0 ≤ major R H θ x := by
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hH
  have := zero_lt_one.trans_le (one_le hR hH θ x)
  unfold major
  positivity

theorem continuous_weight (R H : ℝ) (θ : Source n) :
    Continuous (weight R H θ) := by
  unfold weight transverse
  fun_prop

theorem continuous_major (hR : 1 ≤ R) (hH : 1 ≤ H) (θ : Source n) :
    Continuous (major R H θ) := by
  exact continuous_const.mul (((continuous_weight R H θ).pow _).inv₀ fun x =>
    (pow_pos (zero_lt_one.trans_le (one_le hR hH θ x)) _).ne')

theorem continuous_tube (hR : 1 ≤ R) (θ : Source n) : Continuous (tube R θ) := by
  exact continuous_const.mul (((continuous_weight R 1 θ).pow _).inv₀ fun x =>
    (pow_pos (zero_lt_one.trans_le (one_le hR le_rfl θ x)) _).ne')

theorem tube_nonneg (hR : 1 ≤ R) (θ x : Source n) : 0 ≤ tube R θ x := by
  have hp := zero_lt_one.trans_le hR
  have := zero_lt_one.trans_le (one_le hR le_rfl θ x)
  unfold tube
  positivity

theorem tube_le (hR : 1 ≤ R) (θ x : Source n) : tube R θ x ≤ 1 := by
  have := zero_lt_one.trans_le (one_le hR le_rfl θ x)
  exact mul_le_one₀ (inv_le_one_of_one_le₀ hR) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le hR le_rfl θ x)))

theorem profile_cont (hR : 1 ≤ R) (r l : ℝ) (θ : Source n) :
    Continuous (profile R r l θ) :=
  (continuous_tube hR θ).comp (continuous_id.add continuous_const)

end
end SedenionicHopf.Tube
