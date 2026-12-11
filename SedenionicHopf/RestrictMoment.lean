import SedenionicHopf.RestrictPartition
import SedenionicHopf.MeanPairPoint
import SedenionicHopf.MeanShell

/-!
# The thin-shell moment of the physical witness

On the full closed shell the scalar cutoff is one. Splitting the
Bargmann trace into the localized difference and the pure window
then costs a factor two on each of their squared Fourier norms.
-/

namespace SedenionicHopf.RestrictMoment

open MeasureTheory EuclideanWirtinger GaussianWindowNorms BargmannInput BargmannLinearization
  GaussianCorrelationConsequences MeanRemainder RestrictPartition Metric
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {T S R l : ℝ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ}

private def shell (R l : ℝ) := {ξ : Source 1 | R^2/2 ≤ ‖ξ‖^2 / l^2 ∧ ‖ξ‖^2 / l^2 ≤ R^2}

private def term (R l : ℝ) (Φ : Source 1 → ℂ) (ξ : Source 1) : ℝ :=
  (R^2 - ‖ξ‖^2/l^2) * Real.exp (π * ‖ξ‖^2/l) * ‖𝓕 Φ ξ‖^2

private theorem finite (hr : 0 < R) (hl : 0 < l) (hi : Integrable Φ) :
    IntegrableOn (term R l Φ) (shell R l) := by
  have hc : Continuous (term R l Φ) := by
    have ht : Continuous (𝓕 Φ) := FourierPositive.continuous_transform hi
    unfold term
    exact Continuous.mul (by fun_prop) (ht.norm.pow 2)
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R*l))).mono_set ?_
  intro ξ hξ
  rw [mem_closedBall_zero_iff]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (div_le_iff₀ (by positivity : 0 < l^2)).mp hξ.2

private theorem scalar (u t : ℝ) (hu : 0 ≤ u) (R : ℝ) (b w : ℂ) :
    R^4 * (u * ‖(Real.exp (t/2) : ℂ) * b‖^2) ≤
      2 * (u * Real.exp t * ‖(↑(R^2) : ℂ) * (b - w)‖^2) +
      2 * R^4 * (u * Real.exp t * ‖w‖^2) := by
  have hb : ‖b‖^2 ≤ 2 * (‖b-w‖^2 + ‖w‖^2) := by
    have h := norm_add_le (b-w) w
    rw [sub_add_cancel] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
  have he : Real.exp (t/2)^2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, he]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R^4*u*Real.exp t)]

open private MeanPairPoint.plateau from SedenionicHopf.MeanPairPoint

/-- Compare the unnormalized shell moment with the cutoff spectrum and
the residual Gaussian moment. No pointwise lift estimate is needed here. -/
theorem comparison (hS : 0 < S) (hr : 0 < R) (hu : 1 + (S^2)⁻¹ ≤ 1.1)
    (hi : Integrable Φ) (he : 𝓕 Φ = spectrum T S R G) :
    let l := 1 + (S^2)⁻¹
    R^4 * MeanShell.mass T S R G ≤ 2 * moment R l Φ +
      2 * R^4 * moment R l (fun x : Source 1 => (W S x : ℂ)) := by
  intro l
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hlp : 0 < l := zero_lt_one.trans_le hl
  let w := fun x : Source 1 => (W S x : ℂ)
  have hw : Integrable w := (gaussian (pow_pos hS 2)).1.ofReal
  have h₁ := (finite hr hlp hi).const_mul 2
  have h₂ := (finite hr hlp hw).const_mul (2*R^4)
  have hs : Measurable (fun ξ : Source 1 => ‖ξ‖^2 / l^2) := by fun_prop
  have hU : MeasurableSet (shell R l) :=
    (measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_const)
  change R^4 * (∫ ξ in shell R l, (R^2 - ‖ξ‖^2/l^2) * ‖deconvolved l (field T G) ξ‖^2) ≤
    2 * (∫ ξ in shell R l, term R l Φ ξ) + 2*R^4 * ∫ ξ in shell R l, term R l w ξ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_mono_of_nonneg _ (h₁.add h₂)
  · filter_upwards [ae_restrict_mem hU] with ξ hξ
    simp only [Pi.add_apply, term, he, MeanRemainder.spectrum, MeanMultiplier.band, MeanPairPoint.plateau hr hl hu ξ hξ,
      Complex.ofReal_one, one_mul, deconvolved]
    rw [show π * ‖ξ‖^2 / (2*l) = π * ‖ξ‖^2 / l / 2 by ring]
    exact scalar _ (π * ‖ξ‖ ^ 2 / l) (sub_nonneg.mpr hξ.2) R (𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ)
      (𝓕 w ξ)
  · filter_upwards [ae_restrict_mem hU] with ξ hξ
    exact mul_nonneg (by positivity : 0 ≤ R^4) (mul_nonneg (sub_nonneg.mpr hξ.2) (sq_nonneg _))

end
end SedenionicHopf.RestrictMoment
