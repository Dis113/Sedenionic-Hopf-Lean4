import SedenionicHopf.MeanMultiplier

/-!
# Resolving the trace multiplier on a fixed annulus

Inverting the Laplacian on the support of the cutoff leaves a factor
of R⁻¹ on the first derivative of the window and R⁻² on the second.
Each differentiated product retains exactly the original cutoff.
-/

namespace SedenionicHopf.MeanFrequency

open EuclideanWirtinger Metric MeanSymbol MeanMultiplier
open scoped Real ContDiff RealInnerProductSpace FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R T : ℝ} {U v : Source n → ℝ}

private theorem leading (hR : 0 < R) (g : Source n → ℂ) (ξ : Source n) :
    main (R⁻¹ • ξ) * (-(π : ℂ)^2 * (‖ξ‖ : ℂ)^2 * g ξ) = localized R g ξ := by
  by_cases hm : MeanCutoff.m (R⁻¹ • ξ) = 0
  · simp [main, localized, band, hm]
  have hi := MeanCutoff.inverse_eq hm
  have hr : MeanCutoff.inverse (R⁻¹ • ξ) * ‖ξ‖ ^ 2 = R ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), mul_pow] at hi
    calc
      _ = (MeanCutoff.inverse (R⁻¹ • ξ) * ((R⁻¹) ^ 2 * ‖ξ‖ ^ 2)) * R ^ 2 := by
        field_simp
      _ = _ := by rw [hi, one_mul]
  have hc := congrArg Complex.ofReal hr
  rw [Complex.ofReal_mul, Complex.ofReal_pow] at hc
  rw [main, localized, ← hc]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

private theorem cancel (hR : 0 < R) (g h : Source n → ℂ) (ξ : Source n) (i : Axis n) :
    main (R⁻¹ • ξ) * (-(π : ℂ) * Complex.I * (⟪ξ,axis i⟫ : ℝ) * g ξ +
      (1/4 : ℂ) * h ξ) +
      ((↑(R⁻¹) : ℂ) * (first i (R⁻¹ • ξ) * localized R g ξ) +
        (↑((R⁻¹)^2) : ℂ) * (second (R⁻¹ • ξ) * localized R h ξ)) = 0 := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [main, localized, first, second, real_inner_smul_left, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  have ep : (π : ℂ)⁻¹ ^ 2 * π = (π : ℂ)⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have er : (R : ℂ)⁻¹ ^ 2 * (R : ℂ)^2 = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]
  calc
    _ = ((π : ℂ)⁻¹ ^ 2 * π - (π : ℂ)⁻¹ * ((R : ℂ)⁻¹ ^ 2 * (R : ℂ)^2)) *
          Complex.I * MeanCutoff.inverse (R⁻¹ • ξ) * band (R⁻¹ • ξ) *
          (⟪ξ,axis i⟫ : ℝ) * g ξ +
        ((R : ℂ)⁻¹ ^ 2 * (R : ℂ)^2 - 1) * second (R⁻¹ • ξ) * band (R⁻¹ • ξ) * h ξ := by
          unfold second
          ring
    _ = _ := by rw [ep, er]; ring

/-- One exact step of the localized scalar recursion at scale R. -/
theorem expand (hR : 0 < R) (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ : Source n) :
    localized R (hat U v) ξ = main (R⁻¹ • ξ) * 𝓕 (trace U v) ξ +
      ∑ i : Axis n, ((↑(R⁻¹) : ℂ) * (first i (R⁻¹ • ξ) * localized R (hat (D (axis i) U) v) ξ) +
        (↑((R⁻¹)^2) : ℂ) *
          (second (R⁻¹ • ξ) * localized R (hat (D (axis i) (D (axis i) U)) v) ξ)) := by
  rw [MeanSymbol.identity hU hv, mul_add, leading hR, add_assoc, Finset.mul_sum,
    ← Finset.sum_add_distrib, eq_comm, add_eq_left]
  exact Finset.sum_eq_zero fun i _ =>
    cancel hR (hat (D (axis i) U) v) (hat (D (axis i) (D (axis i) U)) v) ξ i

end
end SedenionicHopf.MeanFrequency
