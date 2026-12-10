import SedenionicHopf.BallAverages
import SedenionicHopf.ProjectiveTranslation
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Choosing an interior window by averaging

Extend the cost by zero outside the original ball. Convolving it with a
nonnegative even weight gives a nonnegative integrable function of the
center. Its average on the admissible centers is bounded by its total
integral divided by the exact volume of that smaller ball. The same
chosen center retains an unweighted estimate on the larger local ball.
-/

namespace SedenionicHopf.WindowAveraging

open Set Filter MeasureTheory Metric EuclideanWirtinger BallAverages
open scoped Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

private theorem convolution_at (K H : Source n → ℝ) (hk : ∀ x, K (-x) = K x) (c : Source n) :
    (K ⋆ H) c = ∫ y, K y * H (c + y) := by
  rw [convolution_lsmul_swap,
    ← integral_add_left_eq_self (fun y : Source n => K (c - y) • H y) c]
  simp only [sub_add_cancel_left, hk, smul_eq_mul]

private theorem choose {K H : Source n → ℝ}
    (hk : ∀ x, K (-x) = K x) (hK : Integrable K) (hK0 : ∀ x, 0 ≤ K x)
    (hH : Integrable H) (hH0 : ∀ x, 0 ≤ H x)
    {a : ℝ} (ha : 0 < a) :
    ∃ c ∈ ball (0 : Source n) a, (∫ y, K y * H (c + y)) ≤
      ((∫ y, K y) * (∫ z, H z)) / volume.real (ball (0 : Source n) a) := by
  have hi := hK.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hH
  have hn (c : Source n) : 0 ≤ (K ⋆ H) c := by
    rw [convolution_at K H hk]
    exact integral_nonneg (fun y => mul_nonneg (hK0 y) (hH0 _))
  obtain ⟨c,hc,h⟩ := exists_le_setAverage (measure_ball_pos volume (0 : Source n) ha).ne'
    measure_ball_lt_top.ne hi.integrableOn
  rw [setAverage_eq, smul_eq_mul, convolution_at K H hk] at h
  refine ⟨c,hc,h.trans ?_⟩
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (setIntegral_le_integral hi (Eventually.of_forall hn)).trans_eq ?_
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hK hH]
  rfl

private theorem ratio [NeZero n] {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (m I : ℝ) :
    m * I / volume.real (ball (0 : Source n) r) =
      (R / r) ^ (2 * n) * m * (I / volume.real (ball (0 : Source n) R)) := by
  have hv := volume_real_ball_pos (0 : Source n) zero_lt_one
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [volume_real_ball_eq _ hr.le, volume_real_ball_eq _ hR.le, hdim, div_pow]
  field_simp
  ring

/-- A simultaneous weighted bound at radius T and unweighted bound
at radius A. Only the values of H inside the radius R ball are used. -/
theorem exists_center [NeZero n] {K H : Source n → ℝ} {R A T : ℝ}
    (hA : 0 < A) (hAR : A < R) (hTA : T ≤ A)
    (hk : ∀ x, K (-x) = K x) (hK : Integrable K) (hK0 : ∀ x, 0 ≤ K x)
    (hK1 : ∀ x, K x ≤ 1)
    (hi : IntegrableOn H (ball 0 R)) (h0 : ∀ x ∈ ball (0 : Source n) R, 0 ≤ H x) :
    let M := (∫ x in ball (0 : Source n) R, H x) / volume.real (ball (0 : Source n) R)
    ∃ c ∈ ball (0 : Source n) (R - A),
      closedBall c A ⊆ ball 0 R ∧
      IntegrableOn (fun y => H (c + y)) (ball (0 : Source n) A) ∧
      IntegrableOn (fun y => K y * H (c + y)) (ball (0 : Source n) T) ∧
      (∫ y in ball (0 : Source n) T, K y * H (c + y)) ≤
        (R / (R - A)) ^ (2 * n) * (∫ y, K y) * M ∧
      (∫ y in ball (0 : Source n) A, H (c + y)) / volume.real (ball (0 : Source n) A) ≤
        (R / A) ^ (2 * n) * M := by
  let G : Source n → ℝ := (ball (0 : Source n) R).indicator H
  have hg : Integrable G := (integrable_indicator_iff measurableSet_ball).2 hi
  have hg0 (x) : 0 ≤ G x := indicator_nonneg h0 x
  have he : (∫ x, G x) = ∫ x in ball (0 : Source n) R, H x :=
    integral_indicator measurableSet_ball
  have ha := sub_pos.mpr hAR
  have hR := hA.trans hAR
  obtain ⟨c,hc,hbound⟩ := choose hk hK hK0 hg hg0 ha
  have hsub : closedBall c A ⊆ ball 0 R := closedBall_subset_ball'
    (by have h := mem_ball.mp hc; linarith)
  have hloc (y) (hy : y ∈ ball (0 : Source n) A) : G (c + y) = H (c + y) := by
    apply indicator_of_mem
    exact hsub (by simpa [mem_closedBall, dist_eq_norm] using
      (mem_ball_zero_iff.mp hy).le)
  have hh := hg.comp_add_left c
  have hb : Integrable (fun y => K y * G (c+y)) := by
    apply hh.bdd_mul hK.aestronglyMeasurable
    exact ⟨1, fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hK0 y)]; exact hK1 y⟩
  have hw : EqOn (fun y => K y * G (c+y)) (fun y => K y * H (c+y)) (ball 0 T) :=
    fun y hy => congrArg (K y * ·) (hloc y (ball_subset_ball hTA hy))
  refine ⟨c,hc,hsub,hh.integrableOn.congr_fun (fun y hy => hloc y hy) measurableSet_ball,
    hb.integrableOn.congr_fun hw measurableSet_ball,?_,?_⟩
  · rw [← setIntegral_congr_fun measurableSet_ball (fun y hy => hw hy)]
    rw [he, ratio hR ha] at hbound
    exact (setIntegral_le_integral hb
      (Eventually.of_forall fun y => mul_nonneg (hK0 y) (hg0 _))).trans hbound
  · have hle : (∫ y in ball (0 : Source n) A, H (c+y)) ≤ ∫ z in ball (0 : Source n) R, H z := by
      rw [ProjectiveTranslation.integral_ball_translate]
      apply setIntegral_mono_set hi _ (Eventually.of_forall (ball_subset_closedBall.trans hsub))
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact h0 _ hz
    have hr := ratio (n := n) hR hA 1 (∫ z in ball (0 : Source n) R, H z)
    rw [one_mul, mul_one] at hr
    exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq hr

end
end SedenionicHopf.WindowAveraging
