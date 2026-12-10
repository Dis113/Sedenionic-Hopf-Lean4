import SedenionicHopf.GaussianOverlap
import SedenionicHopf.BallOverlap
import SedenionicHopf.KernelBallIntegral

/-!
# An explicit finite-radius Fourier obstruction

For actual homogeneous coordinates on an actual Euclidean ball, the
Fourier lower bound, the overlap-volume identity, the first-moment boundary
estimate, and the Gaussian upper bound give an explicit numerical
inequality. No asymptotic error term or auxiliary integral inequality is
assumed. The Gaussian overlap estimate is an input to this integral argument.
Chapter20LocalGap derives it from a small mean metric deficit and
holomorphic contractivity in the proof of Theorem 20.5.
-/

namespace SedenionicHopf.LocalFourierObstruction

open MeasureTheory Metric Set
open scoped FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Lebesgue measure restricted to the actual ball used in the argument. -/
def ballMeasure (T : ℝ) : Measure V := volume.restrict (ball (0 : V) T)

instance ballMeasure_isFinite (T : ℝ) : IsFiniteMeasure (ballMeasure (V := V) T) :=
  ⟨by simpa [ballMeasure] using
    (show volume (ball (0 : V) T) < ⊤ from measure_ball_lt_top)⟩

theorem ballMeasure_real_univ (T : ℝ) :
    (ballMeasure (V := V) T).real univ = volume.real (ball (0 : V) T) := by
  simp [ballMeasure, measureReal_def]

theorem ballMeasure_le_volume (T : ℝ) : ballMeasure (V := V) T ≤ volume :=
  Measure.restrict_le_self

/-- The absolute first moment of the real-valued test. -/
def firstMoment (a : SchwartzMap V ℂ) : ℝ := ∫ v, ‖v‖ * |(a v).re|

theorem firstMoment_integrable (a : SchwartzMap V ℂ) :
    Integrable (fun v => ‖v‖ * |(a v).re|) := by
  apply (a.integrable_pow_mul volume 1).mono'
    (continuous_norm.mul ((Complex.continuous_re.comp a.continuous).abs)).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), pow_one]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)

theorem firstMoment_nonneg (a : SchwartzMap V ℂ) : 0 ≤ firstMoment a :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)

theorem integral_real_eq_fourier_zero (a : SchwartzMap V ℂ) :
    (∫ v, (a v).re) = (𝓕 a 0).re := by
  have h : 𝓕 a 0 = ∫ v, a v := by simp [Real.fourierIntegral_eq]
  rw [h]
  exact integral_re a.integrable

variable [Nontrivial V]

/-- The scalar kernel integral with its explicit first-moment boundary
error. This statement does not need Fourier positivity. -/
theorem scalar_integral_lower_bound (a : SchwartzMap V ℂ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    R ^ Module.finrank ℝ V * volume.real (ball (0 : V) T) *
        ((𝓕 a 0).re - ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a) ≤
      ∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re
        ∂(ballMeasure T).prod (ballMeasure T) := by
  have hvol := BallAverages.volume_real_ball_pos (0 : V) hT
  have hBoundary := BallOverlap.weighted_overlap_error a.integrable.re
    (firstMoment_integrable a) hT hR.le
  change |(∫ v, (a v).re * BallOverlap.overlapRatio T (R • v)) - ∫ v, (a v).re| ≤
    ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a at hBoundary
  rw [integral_real_eq_fourier_zero] at hBoundary
  have hLower : (𝓕 a 0).re - ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a ≤
      ∫ v, (a v).re * BallOverlap.overlapRatio T (R • v) := by
    change |(∫ v, (a v).re * BallOverlap.overlapRatio T (R • v)) - (𝓕 a 0).re| ≤
      ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a at hBoundary
    linarith [(abs_le.mp hBoundary).1]
  have hRatio : (∫ v, (a v).re * volume.real (ball (0 : V) T ∩ ball (-(R • v)) T)) =
      volume.real (ball (0 : V) T) *
        ∫ v, (a v).re * BallOverlap.overlapRatio T (R • v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    dsimp only [BallOverlap.overlapRatio, BallOverlap.ballOverlapRatio]
    field_simp [hvol.ne']
  change _ ≤ ∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re
    ∂(volume.restrict (ball (0 : V) T)).prod (volume.restrict (ball (0 : V) T))
  rw [KernelBallIntegral.integral_scaled_kernel_eq_overlap
    (a := fun v => (a v).re) a.integrable.re hR T, hRatio]
  calc
    _ = R ^ Module.finrank ℝ V *
        (volume.real (ball (0 : V) T) *
          ((𝓕 a 0).re - ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hLower hvol.le) (pow_nonneg hR.le _)

/-- The finite-radius numerical obstruction assembled from actual
Fourier integrals, Euclidean balls and normalized homogeneous projectors.
It is the complete integral-comparison step of Theorem 20.5, with a stated
Gaussian-overlap hypothesis and an explicit boundary error. -/
theorem quantitative_fourier_obstruction {d : ℕ} [NeZero d]
    {a : SchwartzMap V ℂ} (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    {R T ε : ℝ} (hR : 0 < R) (hT : 0 < T) (hε : 0 ≤ ε)
    (G : V → ProjectiveProjector.CVec d) (hG : Measurable G)
    (hGNonzero : ∀ᵐ x ∂ballMeasure T, G x ≠ 0)
    (hOverlap : ∀ᵐ xy ∂(ballMeasure T).prod (ballMeasure T), ‖xy.1 - xy.2‖ ≤ R →
      (Matrix.trace (ProjectiveProjector.projector (G xy.1) *
        ProjectiveProjector.projector (G xy.2))).re ≤
          GaussianOverlap.unitGaussian (xy.1 - xy.2) + ε) :
    (R ^ Module.finrank ℝ V / (d : ℝ)) *
        ((𝓕 a 0).re - ((Module.finrank ℝ V : ℝ) * R / T) * firstMoment a) ≤
      (a 0).re * (1 + ε * volume.real (ball (0 : V) R)) := by
  let μ : Measure V := ballMeasure T
  let P : V → FourierProjector.CMat d := fun x => ProjectiveProjector.projector (G x)
  have hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian :=
    Filter.Eventually.of_forall fun x => ProjectiveProjector.isHermitian_projector (G x)
  have hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1 :=
    hGNonzero.mono fun x hx => ProjectiveProjector.trace_projector (G x) hx
  have hLow := FourierTransfer.scalar_lower_bound
    (FourierScaling.dilate_hasNonnegativeFourier ha R hR)
    (FourierScaling.dilate_real haReal R hR) μ P hHerm hTrace
    (ProjectiveProjector.integrable_projector_apply μ hG)
  simp only [FourierScaling.dilate_apply] at hLow
  have hUpper := GaussianOverlap.projector_integral_upper_bound ha haSign R hR
    μ (ballMeasure_le_volume T) G hG hGNonzero hε hOverlap
  have hNumeric := (mul_le_mul_of_nonneg_left (scalar_integral_lower_bound a hR hT)
    (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans (hLow.trans hUpper)
  change _ ≤ (a 0).re * (ballMeasure T).real univ *
    (1 + ε * volume.real (ball (0 : V) R)) at hNumeric
  rw [ballMeasure_real_univ] at hNumeric
  apply (mul_le_mul_right (BallAverages.volume_real_ball_pos (0 : V) hT)).mp
  convert hNumeric using 1 <;> ring

end
end SedenionicHopf.LocalFourierObstruction
