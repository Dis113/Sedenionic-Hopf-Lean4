import SedenionicHopf.BargmannLocalMean
import SedenionicHopf.GaussianFourierTest
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Approximation by the actual Bargmann lift on the half ball

After translating the input by the evaluation point, subtract the
Gaussian of total mass one times the central value. The vector integral
of that difference vanishes on the inner ball. A Gaussian of variance
twice as large controls the tail with an explicit exponential saving.
-/

namespace SedenionicHopf.BargmannApproximation

open MeasureTheory Metric Set Filter Complex EuclideanWirtinger BargmannLift
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T M : ℝ} {z : Source n}

private def kernel (G : Source n → Source d) (z w : Source n) : Source d :=
  (BargmannIntegral.coherent (ComplexStructure.canonical n) z w *
    (Real.exp (-π * ‖w‖ ^ 2) : ℂ)) • G w

private def difference (G : Source n → Source d) (T : ℝ) (z y : Source n) : Source d :=
  (ball (0 : Source n) T).indicator (kernel G z) (z + y) -
    Real.exp (-π * ‖y‖ ^ 2) • G z

private theorem kernel_translate (G : Source n → Source d) (z y : Source n) :
    kernel G z (z + y) =
      Real.exp (-π * ‖y‖ ^ 2) • (Complex.exp (-(π : ℂ) * ⟪z,y⟫_ℂ) • G (z+y)) := by
  have he (x : Source n) : (‖x‖ : ℂ)^2 = ⟪x, x⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have hh (u w : Source n) : (ComplexStructure.canonical n).hermitian u w = ⟪w,u⟫_ℂ := by
    simp [ComplexStructure.hermitian_eq_sum, PiLp.inner_apply, Complex.inner]
  rw [kernel, ← Complex.coe_smul, smul_smul]
  simp only [BargmannIntegral.coherent, hh, ofReal_exp, ofReal_mul, ofReal_pow, ofReal_neg,
    he, inner_add_left, inner_add_right, ← Complex.exp_add]
  ring_nf

private theorem cancellation (hG : DifferentiableOn ℂ G (ball 0 T))
    (hz : z ∈ ball (0 : Source n) (T / 2)) :
    (∫ y in closedBall (0 : Source n) (T / 2), difference G T z y) = 0 := by
  have hm : MapsTo (fun y => z + y) (closedBall (0 : Source n) (T / 2)) (ball 0 T) := by
    intro y hy
    rw [mem_ball_zero_iff] at hz ⊢
    rw [mem_closedBall, dist_zero_right] at hy
    exact (norm_add_le z y).trans_lt (by linarith)
  let f (y : Source n) := Complex.exp (-(π : ℂ) * ⟪z,y⟫_ℂ) • G (z+y) - G z
  have hf : DifferentiableOn ℂ f (closedBall (0 : Source n) (T / 2)) := by
    have hl : Differentiable ℂ (fun y => ⟪z, y⟫_ℂ) := (innerSL ℂ z).differentiable
    have he : Differentiable ℂ (fun y => Complex.exp (-(π : ℂ) * ⟪z,y⟫_ℂ)) :=
      (hl.const_mul _).cexp
    exact (he.differentiableOn.smul (hG.comp (differentiable_id.const_add z).differentiableOn hm)).sub
      (differentiableOn_const _)
  rw [← BargmannLocalMean.zero_mean hf (by simp [f])]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y hy
  simp only [difference, indicator_of_mem (hm hy), kernel_translate, f, smul_sub]

private theorem gaussian_mass (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ y : Source n, Real.exp (-a * ‖y‖ ^ 2)) = (π / a)^n := by
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha, hdim]
  push_cast
  rw [show 2 * (n : ℝ) / 2 = n by ring, Real.rpow_natCast]

private theorem difference_integral (hi : ∀ j, Integrable (fun w => G w j) (ballMeasure T))
    (z : Source n) :
    Integrable (difference G T z) ∧
    (∫ y, difference G T z y) =
      toEuclidean (lift (ComplexStructure.canonical n) T (fun w j => G w j) z) - G z := by
  let cs := ComplexStructure.canonical n
  let g (w : Source n) (j : Fin d) := G w j
  let B := ball (0 : Source n) T
  have hi' : ∀ j, Integrable (fun w => g w j) (ballMeasure T) := hi
  have hk : IntegrableOn (kernel G z) B := by
    have hh := integrable_toEuclidean (fun j =>
      BargmannIntegral.integrable_coherent_mul cs (integrable_weightedInput hi' j)
        (ae_norm_le_ball T) z)
    change Integrable (kernel G z) (ballMeasure T)
    convert hh using 1
    funext w
    ext j
    simp [kernel, cs, g, PiLp.smul_apply, weightedInput, mul_assoc]
  have hwide := (integrable_indicator_iff measurableSet_ball).mpr hk
  have hs := ((measurePreserving_add_left volume z).integrable_comp
    hwide.aestronglyMeasurable).mpr hwide
  have hg := (GaussianFourierTest.integrable_real_gaussian
    (V := Source n) Real.pi_pos).smul_const (G z)
  refine ⟨hs.sub hg, ?_⟩
  change (∫ y, ((B.indicator (kernel G z)) ∘ (fun x => z + x)) y -
      Real.exp (-π * ‖y‖ ^ 2) • G z) = _
  rw [integral_sub hs hg, Function.comp_def, integral_add_left_eq_self,
    integral_indicator measurableSet_ball, integral_smul_const, gaussian_mass n Real.pi_pos,
    div_self Real.pi_ne_zero, one_pow, one_smul, toEuclidean_lift_eq_integral _ hi']
  rfl

private theorem difference_bound (hT : 0 < T) (hM : 0 ≤ M)
    (hb : ∀ w ∈ ball (0 : Source n) T, ‖G w‖ * Real.exp (-π * ‖w‖ ^ 2 / 2) ≤ M)
    (hz : z ∈ ball (0 : Source n) (T / 2)) (y : Source n) :
    ‖difference G T z y‖ * Real.exp (-π * ‖z‖ ^ 2 / 2) ≤
      2 * M * Real.exp (-π * ‖y‖ ^ 2 / 2) := by
  have hk : ‖(ball (0 : Source n) T).indicator (kernel G z) (z+y)‖ *
      Real.exp (-π * ‖z‖ ^ 2 / 2) ≤ M * Real.exp (-π * ‖y‖ ^ 2 / 2) := by
    by_cases h : z + y ∈ ball (0 : Source n) T
    · rw [indicator_of_mem h]
      have he := weighted_integrand_norm (ComplexStructure.canonical n) z (z+y)
        (fun j => G (z+y) j)
      rw [add_sub_cancel_left] at he
      exact he.trans_le (mul_le_mul_of_nonneg_right (hb _ h) (Real.exp_pos _).le)
    · rw [indicator_of_not_mem h, norm_zero, zero_mul]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hgz := hb z (ball_subset_ball (by linarith : T / 2 ≤ T) hz)
  have hs : ‖Real.exp (-π * ‖y‖ ^ 2) • G z‖ * Real.exp (-π * ‖z‖ ^ 2 / 2) ≤
      M * Real.exp (-π * ‖y‖ ^ 2 / 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc, mul_comm]
    apply mul_le_mul hgz _ (Real.exp_pos _).le hM
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖y‖)])
  unfold difference
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  linarith only [hk,hs]

private theorem tail_bound (hT : 0 < T) (hM : 0 ≤ M)
    (hb : ∀ w ∈ ball (0 : Source n) T, ‖G w‖ * Real.exp (-π * ‖w‖ ^ 2 / 2) ≤ M)
    (hz : z ∈ ball (0 : Source n) (T / 2)) (y : Source n)
    (hy : y ∈ (closedBall (0 : Source n) (T / 2))ᶜ) :
    ‖difference G T z y‖ * Real.exp (-π * ‖z‖ ^ 2 / 2) ≤
      (2 * M * Real.exp (-π * T ^ 2 / 16)) * Real.exp (-(π / 4) * ‖y‖ ^ 2) := by
  have h : T / 2 < ‖y‖ := by simpa [mem_closedBall] using hy
  refine (difference_bound hT hM hb hz y).trans ?_
  rw [mul_assoc (2 * M), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h' : T ^ 2 ≤ 4 * ‖y‖ ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]

/-- On the half ball the actual lift approximates the original vector
with an explicit Gaussian tail. The bound is independent of the target
dimension. -/
theorem approximation (hT : 0 < T) (hG : DifferentiableOn ℂ G (ball 0 T))
    (hi : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM : 0 ≤ M)
    (hb : ∀ w ∈ ball (0 : Source n) T, ‖G w‖ * Real.exp (-π * ‖w‖ ^ 2 / 2) ≤ M)
    (hz : z ∈ ball (0 : Source n) (T / 2)) :
    ‖toEuclidean (lift (ComplexStructure.canonical n) T (fun w j => G w j) z) - G z‖ *
      Real.exp (-π * ‖z‖ ^ 2 / 2) ≤ 2 * 4 ^ n * M * Real.exp (-π * T ^ 2 / 16) := by
  let S := (closedBall (0 : Source n) (T / 2))ᶜ
  let C := 2 * M * Real.exp (-π * T ^ 2 / 16)
  have hC : 0 ≤ C := by unfold C; positivity
  have hg := (GaussianFourierTest.integrable_real_gaussian (V := Source n)
    (by positivity : 0 < π / 4)).const_mul C
  obtain ⟨hD,he⟩ := difference_integral hi z
  rw [← he, ← integral_add_compl (s := closedBall (0 : Source n) (T / 2))
    measurableSet_closedBall hD, cancellation hG hz, zero_add]
  calc
    _ ≤ (∫ y in S, ‖difference G T z y‖) * Real.exp (-π * ‖z‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (Real.exp_pos _).le
    _ = ∫ y in S, ‖difference G T z y‖ * Real.exp (-π * ‖z‖ ^ 2 / 2) :=
      (integral_mul_const _ _).symm
    _ ≤ ∫ y in S, C * Real.exp (-(π / 4) * ‖y‖ ^ 2) :=
      setIntegral_mono_on (hD.norm.mul_const _).integrableOn hg.integrableOn
        measurableSet_closedBall.compl (tail_bound hT hM hb hz)
    _ ≤ ∫ y : Source n, C * Real.exp (-(π / 4) * ‖y‖ ^ 2) :=
      setIntegral_le_integral hg (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_const_mul, gaussian_mass n (by positivity), show π / (π / 4) = 4 by field_simp]
      dsimp [C]
      ring

end
end SedenionicHopf.BargmannApproximation
