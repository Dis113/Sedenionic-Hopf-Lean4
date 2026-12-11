import SedenionicHopf.Chapter20Band

/-!
# Passing from the trace spectrum to the filtered first-moment witness

The frequency cutoff is supported in the ball of radius 2R. The
exponentially weighted Gaussian costs at most twice the window volume.
-/

namespace SedenionicHopf.GlobalSpectrum

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  GaussianWindowNorms RestrictBands BargmannLinearization
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {S R l T : ℝ} {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ}

private def majorant (S : ℝ) (ξ : Source 1) : ℝ :=
  (S^2)^2 * Real.exp (-π * ‖ξ‖^2 / (S^2)⁻¹)

private theorem window (hS : 1 ≤ S) (hl : 1 ≤ l) (ξ : Source 1) :
    Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 (fun x : Source 1 => (W S x : ℂ)) ξ‖^2 ≤
      majorant S ξ := by
  rw [GaussianWindowFourier.norm_sq (zero_lt_one.trans_le hS), pow_one, mul_left_comm,
    ← Real.exp_add, majorant]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp, div_inv_eq_mul]
  have h := (div_le_self (by positivity : 0 ≤ π * ‖ξ‖^2) hl).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS (n := 2)))
  linarith only [h]

private theorem total (hp : 0 < S) :
    Integrable (majorant S) ∧ (∫ ξ, majorant S ξ) = S^2 := by
  obtain ⟨hi,he⟩ := gaussian (n := 1) (by positivity : 0 < (S^2)⁻¹)
  refine ⟨hi.const_mul _,?_⟩
  unfold majorant
  rw [integral_const_mul, he, pow_one]
  field_simp
  exact sq _

private theorem scalar (R t : ℝ) (m b w : ℂ) (hm : ‖m‖ ≤ 1) :
    Real.exp t * ‖(↑(R^2) : ℂ) * (m * (b-w))‖^2 ≤
      2 * R^4 * (‖(Real.exp (t/2) : ℂ) * b‖^2 + Real.exp t * ‖w‖^2) := by
  have h₁ : ‖m * (b-w)‖^2 ≤ 2 * (‖b‖^2 + ‖w‖^2) := by
    have h : ‖m * (b-w)‖ ≤ ‖b‖+‖w‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (norm_sub_le _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
  have he : Real.exp (t/2)^2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow,
    norm_mul (Real.exp (t/2) : ℂ), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (sq_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
  ring

private theorem point (hS : 1 ≤ S) (he : 𝓕 Φ = MeanRemainder.spectrum T S R G) (ξ : Source 1) :
    let l := 1 + (S^2)⁻¹
    Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 Φ ξ‖^2 ≤
      2 * R^4 * (‖deconvolved l (field T G) ξ‖^2 + majorant S ξ) := by
  intro l
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hm : ‖MeanMultiplier.band (R⁻¹ • ξ)‖ ≤ 1 := by
    rw [MeanMultiplier.band, Complex.norm_real, Real.norm_of_nonneg (MeanCutoff.nonneg _)]
    exact MeanCutoff.le_one _
  rw [he, MeanRemainder.spectrum]
  refine (scalar R _ _ _ _ hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [deconvolved, div_div, mul_comm l 2]
  exact add_le_add le_rfl (window hS hl ξ)

/-- A linear bound for the deconvolved trace suffices for the global
energy input of the restriction argument. -/
theorem transfer {A : ℝ} (hS : 1 ≤ S) (hr : 0 < R)
    (he : 𝓕 Φ = MeanRemainder.spectrum T S R G)
    (hi : Integrable (fun ξ => ‖deconvolved (1+(S^2)⁻¹) (field T G) ξ‖^2))
    (hm : (∫ ξ in closedBall (0 : Source 1) (2*R),
      ‖deconvolved (1+(S^2)⁻¹) (field T G) ξ‖^2) ≤ A * (S^2/2)) :
    weighted (1+(S^2)⁻¹) Φ ≤ (2*A+4) * (S^2/2) * R^4 := by
  let l := 1+(S^2)⁻¹
  let U := closedBall (0 : Source 1) (2*R)
  let f := fun ξ => ‖deconvolved l (field T G) ξ‖^2
  have hz (ξ : Source 1) (hξ : ξ ∉ U) : Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 Φ ξ‖^2 = 0 := by
    rw [Chapter20Band.supported hr he ξ (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hξ))]
    simp
  obtain ⟨hg,heq⟩ := total (zero_lt_one.trans_le hS)
  have hug : (∫ ξ in U, majorant S ξ) ≤ S^2 :=
    (setIntegral_le_integral hg (Eventually.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans_eq heq
  unfold weighted
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ ξ in U, 2 * R^4 * (f ξ + majorant S ξ) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ((hi.add hg).const_mul _).integrableOn (Eventually.of_forall (point hS he))
    _ ≤ 2 * R^4 * (A * (S^2/2) + S^2) := by
      rw [integral_const_mul, integral_add hi.integrableOn hg.integrableOn]
      exact mul_le_mul_of_nonneg_left (add_le_add hm hug) (by positivity)
    _ = _ := by ring

end
end SedenionicHopf.GlobalSpectrum
