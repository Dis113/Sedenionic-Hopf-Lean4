import SedenionicHopf.GlobalSpectrum

/-!
# Weighted spectrum of the filtered witness in arbitrary dimension

The frequency cutoff is supported in the ball of radius 2R. The
exponentially weighted Gaussian costs at most 2^n times the window volume.
-/

namespace SedenionicHopf.SliceGlobalSpectrum

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  GaussianWindowNorms BargmannLinearization
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {S R l T : ℝ} {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ}

/-- The frequency cutoff of the first-moment witness confines the spectrum
to the ball of radius 2R. -/
theorem supported
    (hr : 0 < R) (he : 𝓕 Φ = MeanRemainder.spectrum T S R G) (η : Source n)
    (hη : 2*R < ‖η‖) : 𝓕 Φ η = 0 := by
  have h : MeanCutoff.m (R⁻¹ • η) = 0 := by
    by_contra hn
    have hu := (MeanCutoff.support n (subset_tsupport _ hn)).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), inv_mul_lt_iff₀ hr] at hu
    linarith
  simp only [he, MeanRemainder.spectrum, MeanMultiplier.band, h,
    Complex.ofReal_zero, zero_mul, mul_zero]

private def majorant (S : ℝ) (ξ : Source n) : ℝ :=
  ((S^2)^n)^2 * Real.exp (-π * ‖ξ‖^2 / (S^2)⁻¹)

private theorem window (hS : 1 ≤ S) (hl : 1 ≤ l) (ξ : Source n) :
    Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖^2 ≤
      majorant S ξ := by
  rw [GaussianWindowFourier.norm_sq (zero_lt_one.trans_le hS), mul_left_comm,
    ← Real.exp_add, majorant]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp, div_inv_eq_mul]
  have h := (div_le_self (by positivity : 0 ≤ π * ‖ξ‖^2) hl).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS (n := 2)))
  linarith only [h]

private theorem total (n : ℕ) (hp : 0 < S) :
    Integrable (majorant (n := n) S) ∧ (∫ ξ : Source n, majorant S ξ) = (S^2)^n := by
  obtain ⟨hi,he⟩ := gaussian (n := n) (by positivity : 0 < (S^2)⁻¹)
  refine ⟨hi.const_mul _,?_⟩
  unfold majorant
  rw [integral_const_mul, he, inv_pow]
  field_simp
  exact sq _

open private GlobalSpectrum.scalar from SedenionicHopf.GlobalSpectrum

private theorem point (hS : 1 ≤ S) (he : 𝓕 Φ = MeanRemainder.spectrum T S R G) (ξ : Source n) :
    let l := 1 + (S^2)⁻¹
    Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 Φ ξ‖^2 ≤
      2 * R^4 * (‖deconvolved l (field T G) ξ‖^2 + majorant S ξ) := by
  intro l
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hm : ‖MeanMultiplier.band (R⁻¹ • ξ)‖ ≤ 1 := by
    rw [MeanMultiplier.band, Complex.norm_real, Real.norm_of_nonneg (MeanCutoff.nonneg _)]
    exact MeanCutoff.le_one _
  rw [he, MeanRemainder.spectrum]
  refine (GlobalSpectrum.scalar R _ _ _ _ hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [deconvolved, div_div, mul_comm l 2]
  exact add_le_add le_rfl (window hS hl ξ)

/-- A linear bound for the deconvolved trace suffices for the global
energy input of the restriction argument. -/
theorem transfer {A : ℝ} (hS : 1 ≤ S) (hr : 0 < R)
    (he : 𝓕 Φ = MeanRemainder.spectrum T S R G)
    (hi : Integrable (fun ξ => ‖deconvolved (1+(S^2)⁻¹) (field T G) ξ‖^2))
    (hm : (∫ ξ in closedBall (0 : Source n) (2*R),
      ‖deconvolved (1+(S^2)⁻¹) (field T G) ξ‖^2) ≤ A * (S^2/2)^n) :
    (∫ ξ, Real.exp (π * ‖ξ‖^2 / (1+(S^2)⁻¹)) * ‖𝓕 Φ ξ‖^2) ≤
      (2*A+2*2^n) * (S^2/2)^n * R^4 := by
  let l := 1+(S^2)⁻¹
  let U := closedBall (0 : Source n) (2*R)
  let f := fun ξ => ‖deconvolved l (field T G) ξ‖^2
  have hz (ξ : Source n) (hξ : ξ ∉ U) : Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 Φ ξ‖^2 = 0 := by
    rw [supported hr he ξ (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hξ))]
    simp
  obtain ⟨hg,heq⟩ := total n (zero_lt_one.trans_le hS)
  have hug : (∫ ξ in U, majorant S ξ) ≤ (S^2)^n :=
    (setIntegral_le_integral hg (Eventually.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans_eq heq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ ξ in U, 2 * R^4 * (f ξ + majorant S ξ) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ((hi.add hg).const_mul _).integrableOn (Eventually.of_forall (point hS he))
    _ ≤ 2 * R^4 * (A * (S^2/2)^n + (S^2)^n) := by
      rw [integral_const_mul, integral_add hi.integrableOn hg.integrableOn]
      exact mul_le_mul_of_nonneg_left (add_le_add hm hug) (by positivity)
    _ = _ := by
      rw [div_pow]
      field_simp
      ring

end
end SedenionicHopf.SliceGlobalSpectrum
