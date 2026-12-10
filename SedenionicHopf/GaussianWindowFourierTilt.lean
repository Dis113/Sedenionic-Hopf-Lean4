import SedenionicHopf.GaussianWindowFourier

/-!
# Exponential moment of the spectral window in Section 20

For λ = 1 + S⁻², the exponential weight in the inner frequency region
leaves a Gaussian with positive decay rate on the whole space. We compute
the full integral and bound the excess over one after normalization.
-/

namespace SedenionicHopf.GaussianWindowFourierTilt

open MeasureTheory EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {S : ℝ}

/-- The squared scale of the tilted Gaussian is `(1 + 1/(2*S² + 1))/(2*S²)`. -/
private theorem tilted (hS : 0 < S) (ξ : Source n) :
    Real.exp (π * ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹)) *
      ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2 =
        ((S ^ 2) ^ n) ^ 2 *
          Real.exp (-π * ‖ξ‖ ^ 2 / ((1 + 1 / (2 * S ^ 2 + 1)) / (2 * S ^ 2))) := by
  rw [GaussianWindowFourier.norm_sq hS, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The exact normalized integral, including integrability before normalization. -/
theorem integral_eq (n : ℕ) (hS : 0 < S) :
    Integrable (fun ξ : Source n => Real.exp (π * ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹)) *
      ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ∧
      ((S ^ 2 / 2) ^ n)⁻¹ * (∫ ξ : Source n, Real.exp (π * ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹)) *
        ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) =
          (1 + 1 / (2 * S ^ 2 + 1)) ^ n := by
  obtain ⟨hi,hv⟩ := gaussian (n := n)
    (show 0 < (1 + 1 / (2 * S ^ 2 + 1)) / (2 * S ^ 2) by positivity)
  simp_rw [tilted hS]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv, ← inv_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
    ← mul_pow, ← mul_pow]
  congr 1
  field_simp
  ring

private theorem pow_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + t)).trans ?_
    have hh := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)))
      (mul_nonneg ht (sub_nonneg.mpr ht'))
    linarith

/-- A two-sided bound for every positive scale, in particular for `S ≥ 1`. -/
theorem bounds (n : ℕ) (hS : 0 < S) :
    ((S ^ 2 / 2) ^ n)⁻¹ * (∫ ξ : Source n, Real.exp (π * ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹)) *
      ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ∈
        Set.Icc (1 : ℝ) (1 + ((2 ^ n - 1) / 2) / S ^ 2) := by
  rw [(integral_eq n hS).2]
  have ht : 0 ≤ 1 / (2 * S ^ 2 + 1) := by positivity
  have ht' : 1 / (2 * S ^ 2 + 1) ≤ 1 :=
    div_le_self zero_le_one (by linarith [sq_nonneg S])
  refine ⟨one_le_pow₀ (le_add_of_nonneg_right ht), (pow_bound n ht ht').trans ?_⟩
  calc
    _ ≤ 1 + (2 ^ n - 1) * (1 / (2 * S ^ 2)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one))
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
    _ = _ := by ring

end

end SedenionicHopf.GaussianWindowFourierTilt
