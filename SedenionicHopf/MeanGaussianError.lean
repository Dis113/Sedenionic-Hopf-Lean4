import SedenionicHopf.MeanGaussianTerm
import SedenionicHopf.MeanRemainder

/-!
# The Gaussian term is negligible in Theorem 20.13

On the support of the annular multiplier the frequency has norm at least
one half. This gap allows us to reserve a fixed fraction of the Gaussian
exponent for decay in the window scale, uniformly in the shell radius.
-/

namespace SedenionicHopf.MeanGaussianError

open MeasureTheory Filter EuclideanWirtinger MeanGaussianTerm WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {C S R lam : ℝ}

private theorem cutoff_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ ξ : Source n, DualSymbol.cutoff R lam ξ ≤ C := by
  obtain ⟨C, hC, h⟩ := DualCutoff.shell n 0
  refine ⟨C, hC, ?_⟩
  intro R lam hr hl hu ξ
  have hi := h hr hl hu ξ
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (DualCutoff.nonneg _), pow_zero,
    one_mul] at hi
  exact hi.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num))))

private theorem exponent (hS : 1 ≤ S) (hl : 1 ≤ lam) (ξ : Source n) (hξ : 1 / 2 ≤ ‖ξ‖) :
    π * ‖ξ‖ ^ 2 / (2 * lam) + -(2 * π * S ^ 2) * ‖ξ‖ ^ 2 ≤
      -π * S ^ 2 / 8 + -π * S ^ 2 * ‖ξ‖ ^ 2 := by
  have hd : π * ‖ξ‖ ^ 2 / (2 * lam) ≤ π * ‖ξ‖ ^ 2 / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hm : π * ‖ξ‖ ^ 2 ≤ π * S ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ hS)) (sq_nonneg _)
  have hx : 1 / 4 ≤ ‖ξ‖ ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ π * S ^ 2)]

private theorem pointwise (hC : 0 ≤ C) (hs : 1 ≤ S) (hr : 1 ≤ R)
    (ξ : Source n) (hc : DualSymbol.cutoff R (1 + (S ^ 2)⁻¹) ξ ≤ C) :
    error S R ξ ≤ C * ((S ^ 2) ^ n) ^ 2 * Real.exp (-π * S ^ 2 / 8) *
      Real.exp (-π * S ^ 2 * ‖ξ‖ ^ 2) := by
  let lam := 1 + (S ^ 2)⁻¹
  have hS := zero_lt_one.trans_le hs
  have hR := zero_lt_one.trans_le hr
  have hl : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  simp only [error, GaussianWindowFourier.norm_sq hS]
  by_cases h : MeanCutoff.m (R⁻¹ • ξ) = 0
  · rw [h, zero_mul, zero_mul, zero_mul]
    positivity
  have hu := (MeanCutoff.support n
    (show R⁻¹ • ξ ∈ tsupport MeanCutoff.m from subset_closure h)).1
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le] at hu
  have hξ : 1 / 2 ≤ ‖ξ‖ := by
    linarith [mul_le_of_le_one_left (norm_nonneg ξ) (inv_le_one_of_one_le₀ hr)]
  have hb : MeanCutoff.m (R⁻¹ • ξ) * DualSymbol.cutoff R lam ξ ≤ C :=
    (mul_le_of_le_one_left (DualCutoff.nonneg _) (MeanCutoff.le_one _)).trans hc
  calc
    _ ≤ C * Real.exp (π * ‖ξ‖ ^ 2 / (2 * lam)) *
        (((S ^ 2) ^ n) ^ 2 * Real.exp (-(2 * π * S ^ 2) * ‖ξ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
        (by positivity)
    _ = C * ((S ^ 2) ^ n) ^ 2 *
        Real.exp (π * ‖ξ‖ ^ 2 / (2 * lam) + -(2 * π * S ^ 2) * ‖ξ‖ ^ 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (C * _), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent hs hl ξ hξ))
        (by positivity)

private theorem estimate (hC : 0 ≤ C) (hs : 1 ≤ S) (hr : 1 ≤ R)
    (hc : ∀ ξ : Source n, DualSymbol.cutoff R (1 + (S ^ 2)⁻¹) ξ ≤ C) :
    Integrable (error (n := n) S R) ∧ (∫ ξ : Source n, error S R ξ) ≤
      C * 2 ^ n * Real.exp (-π * S ^ 2 / 8) * (S ^ 2 / 2) ^ n := by
  let lam := 1 + (S ^ 2)⁻¹
  have hS := zero_lt_one.trans_le hs
  have he : Continuous (error (n := n) S R) := by
    unfold error
    simp_rw [GaussianWindowFourier.norm_sq hS]
    exact ((((MeanCutoff.smooth n).continuous.comp
      (continuous_const.smul continuous_id)).mul (DualSymbol.smooth n R lam).continuous).mul
        (by fun_prop)).mul (by fun_prop)
  have hn (ξ : Source n) : 0 ≤ error S R ξ := mul_nonneg
    (mul_nonneg (mul_nonneg (MeanCutoff.nonneg _) (DualCutoff.nonneg _))
      (Real.exp_pos _).le) (sq_nonneg _)
  have hg : Integrable (fun ξ : Source n => Real.exp (-π * S ^ 2 * ‖ξ‖ ^ 2)) := by
    simpa only [neg_mul] using GaussianFourierTest.integrable_real_gaussian
      (V := Source n) (by positivity : 0 < π * S ^ 2)
  have hi := hg.const_mul (C * ((S ^ 2) ^ n) ^ 2 * Real.exp (-π * S ^ 2 / 8))
  have hj : Integrable (error (n := n) S R) := by
    refine hi.mono' he.aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (hn ξ)]
    exact pointwise hC hs hr ξ (hc ξ)
  refine ⟨hj, (integral_mono hj hi (fun ξ => pointwise hC hs hr ξ (hc ξ))).trans_eq ?_⟩
  rw [integral_const_mul, GaussianCorrelationConsequences.integral_gaussian n
    (BargmannInput.dim n) (by positivity : 0 < S ^ 2), div_pow]
  field_simp
  ring

private theorem absorb {B κ δ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∀ᶠ Q : ℝ in atTop, C * Real.exp (-π * width κ Q ^ 2 / 8) ≤ δ * Real.exp (-B * Q) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (16 * B / (π * κ ^ 2)),
    ExponentialAbsorption.eventually_pow_mul_exp_le (C / δ) 0
      (show B < 2 * B by linarith)] with Q hQ ht hp
  have hq := zero_lt_one.trans_le hQ
  have hh : 16 * B ≤ Q ^ 2 * (π * κ ^ 2) :=
    ((div_le_iff₀ (by positivity : 0 < π * κ ^ 2)).mp ht).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hQ (by decide)) (by positivity))
  have hd : -π * width κ Q ^ 2 / 8 ≤ -(2 * B) * Q := by
    rw [width_sq _ hq.le]
    linarith [mul_le_mul_of_nonneg_right hh hq.le]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hC).trans ?_
  rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ hδ] at hp
  exact hp.trans_eq (mul_comm _ _)

/-- After normalization by the volume of the window, the pure Gaussian
term decays faster than any prescribed exponential, uniformly for R ≥ 1. -/
theorem small (n : ℕ) {B κ δ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      let S := width κ Q
      Integrable (error (n := n) S R) ∧
        (∫ ξ : Source n, error S R ξ) ≤ δ * (S ^ 2 / 2) ^ n * Real.exp (-B * Q) := by
  obtain ⟨C, hC, hc⟩ := cutoff_le n
  filter_upwards [width_large hκ, absorb hB hκ hδ (by positivity : 0 ≤ C * 2 ^ n)]
    with Q hs ha
  intro R hr S
  have hl : 1 ≤ 1 + (S ^ 2)⁻¹ := le_add_of_nonneg_right (by positivity)
  have hu : 1 + (S ^ 2)⁻¹ ≤ 2 := by
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ S from hs) (n := 2))]
  obtain ⟨hi, he⟩ := estimate hC hs hr (hc hr hl hu)
  refine ⟨hi, he.trans ?_⟩
  rw [mul_right_comm δ]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

end
end SedenionicHopf.MeanGaussianError
