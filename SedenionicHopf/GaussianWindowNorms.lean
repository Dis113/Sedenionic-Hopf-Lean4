import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.GaussianLinearSource
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Gaussian localization in the two window norms

A small error on the quarter ball and a global Gaussian majorant
combine into one majorant with twice the variance. The loss in the
exponential rate on the complement is explicit.
-/

namespace SedenionicHopf.GaussianWindowNorms

open MeasureTheory Metric Filter EuclideanWirtinger
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The manuscript's Gaussian window at scale S. -/
def W {n : ℕ} (S : ℝ) (x : Source n) : ℝ :=
  Real.exp (-π * ‖x‖ ^ 2 / S ^ 2)

/-- Reserve half the Gaussian exponent for integrability and use
the other half to control the error outside the quarter ball. -/
theorem combine {n : ℕ} {S T a b : ℝ} (hS : 0 < S) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {e : Source n → ℝ}
    (hl : ∀ x ∈ ball (0 : Source n) (T / 4), |e x| ≤ a * W S x)
    (hg : ∀ x, |e x| ≤ b * W S x) (x : Source n) :
    |e x| ≤ (a + b * Real.exp (-π * T ^ 2 / (32 * S ^ 2))) *
      Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2)) := by
  let H := Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2))
  have hp : 0 ≤ H := (Real.exp_pos _).le
  have he : W S x = H * H := by
    unfold W H
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hx : x ∈ ball (0 : Source n) (T / 4)
  · have hone : H ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (by positivity))
    refine (hl x hx).trans ?_
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right ha hone).trans (le_add_of_nonneg_right (by positivity))) hp
  · have hnorm : T / 4 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hx)
    have htail : H ≤ Real.exp (-π * T ^ 2 / (32 * S ^ 2)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -π * (T / 4) ^ 2 / (2 * S ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
            (pow_le_pow_left₀ (by positivity) hnorm 2) (neg_nonpos.mpr Real.pi_pos.le))
            (by positivity)
        _ = _ := by ring
    refine (hg x).trans ?_
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left htail hb).trans (le_add_of_nonneg_left ha)) hp

/-- Exact mass of the Gaussian with squared scale r. -/
theorem gaussian {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Source n => Real.exp (-π * ‖x‖ ^ 2 / r)) ∧
      (∫ x : Source n, Real.exp (-π * ‖x‖ ^ 2 / r)) = r ^ n := by
  have he (x : Source n) : -π * ‖x‖ ^ 2 / r = -(π / r) * ‖x‖ ^ 2 := by ring
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  have hdim' : (Module.finrank ℝ (Source n) / 2 : ℝ) = (n : ℝ) := by
    rw [hdim]; push_cast; ring
  have ha := div_pos Real.pi_pos hr
  simp_rw [he]
  constructor
  · simpa only [zero_mul, add_zero] using
      GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := Source n) ha 0
  · rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha, hdim', Real.rpow_natCast,
      show π / (π / r) = r by field_simp]

/-- The actual L¹ and L² bounds for a measurable error under the
broadened Gaussian. Both constants come from exact Gaussian integrals. -/
theorem bounds {n : ℕ} [NeZero n] {S C : ℝ} (hS : 0 < S) (hC : 0 ≤ C)
    {e : Source n → ℝ} (hm : AEStronglyMeasurable e volume)
    (h : ∀ x, |e x| ≤ C * Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2))) :
    Integrable e ∧ Integrable (fun x => e x ^ 2) ∧
      (∫ x, |e x|) ≤ C * (2 * S ^ 2) ^ n ∧ Real.sqrt (∫ x, e x ^ 2) ≤ C * S ^ n := by
  obtain ⟨hi,hv⟩ := gaussian (n := n) (show 0 < 2 * S ^ 2 by positivity)
  obtain ⟨hi',hv'⟩ := gaussian (n := n) (show 0 < S ^ 2 by positivity)
  have hsq (x) : e x ^ 2 ≤ C ^ 2 * Real.exp (-π * ‖x‖ ^ 2 / S ^ 2) := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hb
    refine hb.trans_eq ?_
    congr 2
    push_cast
    ring
  have h1 : Integrable e := (hi.const_mul C).mono' hm (by
    filter_upwards with x
    simpa only [Real.norm_eq_abs] using h x)
  have h2 : Integrable (fun x => e x ^ 2) := by
    refine (hi'.const_mul (C ^ 2)).mono' ?_ ?_
    · simpa only [sq] using hm.mul hm
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq x
  refine ⟨h1, h2, ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · exact (integral_mono h1.abs (hi.const_mul C) h).trans_eq
      (by rw [integral_const_mul, hv])
  · exact (integral_mono h2 (hi'.const_mul (C ^ 2)) hsq).trans_eq
      (by rw [integral_const_mul, hv', mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2])

end
end SedenionicHopf.GaussianWindowNorms
