import SedenionicHopf.TubePlateau
import SedenionicHopf.GaussianWindowFourier
import Mathlib.Data.Real.Pi.Bounds

/-!
# The subtracted Gaussian has uniformly small total packet energy
-/

namespace SedenionicHopf.TubeGaussian

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  HopfCapChart GaussianWindowNorms TubePlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {M R r S l : ℝ} {θ : Source n} {m : Source n → ℝ}

private def majorant (S : ℝ) (ξ : Source n) : ℝ :=
  ((S^2)^n)^2 * Real.exp (-π * ‖ξ‖^2 / (S^2)⁻¹)

private theorem total (n : ℕ) (hp : 0 < S) :
    Integrable (majorant (n := n) S) ∧ (∫ ξ : Source n, majorant S ξ) = (S^2)^n := by
  obtain ⟨hi,he⟩ := gaussian (n := n) (by positivity : 0 < (S^2)⁻¹)
  refine ⟨hi.const_mul _,?_⟩
  unfold majorant
  rw [integral_const_mul, he, inv_pow, sq ((S^2)^n), mul_assoc,
    mul_inv_cancel₀ (by positivity : (S^2)^n ≠ 0), mul_one]

/-- For S ≥ 2n one of the two Gaussian savings cancels the volume factor. -/
private theorem absorb (hp : 0 < S) (hSn : 2*(n:ℝ) ≤ S) :
    (S^2)^n ≤ Real.exp (S^2) := by
  rw [← pow_mul]
  have h : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  refine (pow_le_pow_left₀ hp.le h (2*n)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  push_cast
  exact mul_le_mul_of_nonneg_right hSn hp.le

private theorem exponent (hS : 10 ≤ S) (hl : 1 ≤ l)
    {x : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 4*x) :
    π*r^2/(2*l) + π*r^2/(2*l) + -(2*π*S^2)*x^2 ≤
      -(S^2) + -(S^2) + -π*x^2/(S^2)⁻¹ := by
  have hp := Real.pi_pos
  have hs : 100 ≤ S^2 := by nlinarith
  have h1 := one_le_pow₀ (n := 2) hx
  have hu : r^2 ≤ 16*x^2 := (pow_le_pow_left₀ hr hr' 2).trans_eq (by ring)
  have hu' := (div_le_self (by positivity : 0 ≤ π*r^2) hl).trans
    (mul_le_mul_of_nonneg_left hu hp.le)
  have hb := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
  rw [div_inv_eq_mul,show π*r^2/(2*l) + π*r^2/(2*l) = π*r^2/l by ring]
  have hk := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
    (by positivity : 0 ≤ S^2*x^2)
  have hb' := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ π*x^2)
  have hc := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x)
  linarith only [hu',hk,hb',hb,hc,h1]

/-- Above radius R/2, a single Gaussian packet costs at most S⁻².
The spare exponential absorbs all powers of the window width here. -/
theorem energy (hM : 0 ≤ M) (hR : 100*(M+1) ≤ R) (hS : 10 ≤ S)
    (hSn : 2*(n:ℝ) ≤ S) (hl : 1 ≤ l) (hr : 0.7*R ≤ r) (hu : r ≤ 1.01*R) (hθ : ‖θ‖ = 1)
    (hn : ∀ ξ, 0 ≤ m ξ) (hb : ∀ ξ, m ξ ≤ 1)
    (hm : ∀ ξ, m ξ ≠ 0 → ξ ∈ cap R r M θ) :
    (∫ ξ, ‖error S r l m ξ‖^2) ≤ (S^2)⁻¹ := by
  have hp : 0 < S := by linarith
  obtain ⟨hi,he⟩ := total n hp
  have hm' (ξ : Source n) : ‖error S r l m ξ‖^2 ≤
      (Real.exp (-(S^2)) * Real.exp (-(S^2))) * majorant S ξ := by
    unfold majorant
    by_cases hz : m ξ = 0
    · rw [error,hz,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]
      norm_num
      positivity
    obtain ⟨hx,hx',_⟩ := plateau hM hR hr hu hθ (hm ξ hz)
    have hs := exponent hS hl hx (by linarith : 0 ≤ r) (by linarith : r ≤ 4*‖ξ‖)
    rw [error,mul_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn ξ)]
    refine (pow_le_pow_left₀ (mul_nonneg (hn ξ) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hb ξ)) 2).trans ?_
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      GaussianWindowFourier.norm_sq hp,sq (Real.exp _),← Real.exp_add,
      mul_left_comm (Real.exp _) (((S^2)^n)^2),← Real.exp_add,← Real.exp_add,
      mul_left_comm (Real.exp _) (((S^2)^n)^2),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (sq_nonneg _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (Eventually.of_forall hm')).trans ?_
  rw [integral_const_mul,he,Real.exp_neg]
  have hw : (Real.exp (S^2))⁻¹ ≤ (S^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith [Real.add_one_le_exp (S^2)])
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    ((inv_mul_le_iff₀ (by positivity)).mpr (by
      rw [mul_one]
      exact absorb hp hSn))).trans hw

end
end SedenionicHopf.TubeGaussian
