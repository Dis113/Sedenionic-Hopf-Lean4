import SedenionicHopf.GaussianFourierTest
import SedenionicHopf.FourierTransfer
import SedenionicHopf.BallAverages

/-!
# Integrating the Gaussian overlap bound

This is the upper integral estimate in the proof of Theorem 20.5. The
overlap hypothesis remains explicit: this module integrates it, while
the holomorphic arguments producing it are separate obligations.
The error is confined to the actual radius-`R` ball, giving the factor
`volume (ball 0 R)` instead of the volume of the whole domain.
-/

namespace SedenionicHopf.GaussianOverlap

open MeasureTheory Metric Set
open scoped FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The unit-mass Gaussian in the manuscript's Fourier normalization. -/
def unitGaussian (x : V) : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem unitGaussian_nonneg (x : V) : 0 ≤ unitGaussian x := (Real.exp_pos _).le

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem unitGaussian_le_one (x : V) : unitGaussian x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

theorem integrable_unitGaussian : Integrable (unitGaussian : V → ℝ) :=
  GaussianFourierTest.integrable_real_gaussian Real.pi_pos

theorem integral_unitGaussian : (∫ x : V, unitGaussian x) = 1 := by
  simpa only [unitGaussian, div_self Real.pi_ne_zero, Real.one_rpow] using
    (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) Real.pi_pos)

/-- A bounded measurable difference kernel is integrable against every
finite product measure. -/
theorem difference_integrable {f : V → ℝ} (hf : Measurable f)
    {C : ℝ} (hBound : ∀ x, ‖f x‖ ≤ C) (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (fun xy : V × V => f (xy.1 - xy.2)) (μ.prod μ) := by
  exact (integrable_const C).mono'
    (hf.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun xy => hBound (xy.1 - xy.2))

/-- For a finite restriction of Lebesgue measure, a nonnegative difference
kernel has double integral at most mass times its whole-space integral. -/
theorem difference_integral_le {f : V → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (hfNonneg : ∀ x, 0 ≤ f x)
    {C : ℝ} (hBound : ∀ x, ‖f x‖ ≤ C)
    (μ : Measure V) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    (∫ xy : V × V, f (xy.1 - xy.2) ∂μ.prod μ) ≤
      μ.real univ * ∫ v, f v := by
  have hp := difference_integrable hf hBound μ
  rw [integral_prod _ hp]
  calc
    _ ≤ ∫ _x, (∫ v, f v) ∂μ := by
      apply integral_mono hp.integral_prod_left (integrable_const _)
      intro x
      calc
        (∫ y, f (x - y) ∂μ) ≤ ∫ y, f (x - y) :=
          integral_mono_measure hμ (Filter.Eventually.of_forall fun y => hfNonneg (x - y))
            (hfi.comp_sub_left x)
        _ = _ := integral_sub_left_eq_self f volume x
    _ = _ := by simp only [integral_const, smul_eq_mul, measureReal_def]

/-- Gaussian plus an error restricted to the interaction ball. -/
def envelope (R ε : ℝ) (xy : V × V) : ℝ :=
  unitGaussian (xy.1 - xy.2) + ε * BallAverages.ballIndicator R (xy.1 - xy.2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem gaussian_measurable : Measurable (unitGaussian : V → ℝ) := by
  exact (show Continuous (unitGaussian : V → ℝ) from by unfold unitGaussian; fun_prop).measurable

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem gaussian_bound (x : V) : ‖unitGaussian x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (unitGaussian_nonneg x)] using unitGaussian_le_one x

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem indicator_measurable (R : ℝ) :
    Measurable (BallAverages.ballIndicator (V := V) R) :=
  measurable_const.indicator measurableSet_ball

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem indicator_bound (R : ℝ) (x : V) :
    ‖BallAverages.ballIndicator R x‖ ≤ 1 := by
  by_cases hx : x ∈ ball (0 : V) R <;> simp [BallAverages.ballIndicator, hx]

theorem envelope_integrable (R ε : ℝ) (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (envelope R ε) (μ.prod μ) :=
  (difference_integrable gaussian_measurable gaussian_bound μ).add
    ((difference_integrable (indicator_measurable R) (indicator_bound R) μ).const_mul ε)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem envelope_nonneg (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (xy : V × V) :
    0 ≤ envelope R ε xy := by
  apply add_nonneg (unitGaussian_nonneg _)
  exact mul_nonneg hε (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The finite-domain Gaussian integral has an error of order `ε R^m`,
with its exact ball-volume coefficient. -/
theorem envelope_integral_le (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure V) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    (∫ xy, envelope R ε xy ∂μ.prod μ) ≤
      μ.real univ * (1 + ε * volume.real (ball (0 : V) R)) := by
  have hg := difference_integral_le gaussian_measurable integrable_unitGaussian
    unitGaussian_nonneg gaussian_bound μ hμ
  rw [integral_unitGaussian, mul_one] at hg
  have hb := difference_integral_le (indicator_measurable R)
    (BallAverages.integrable_ballIndicator R)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (indicator_bound R) μ hμ
  rw [BallAverages.integral_ballIndicator] at hb
  change (∫ xy, unitGaussian (xy.1 - xy.2) +
    ε * BallAverages.ballIndicator R (xy.1 - xy.2) ∂μ.prod μ) ≤ _
  rw [integral_add (difference_integrable gaussian_measurable gaussian_bound μ)
    ((difference_integrable (indicator_measurable R) (indicator_bound R) μ).const_mul ε),
    integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb hε]

/-- The upper bound for the actual projector integral, derived from a
Gaussian overlap estimate only on distances at most `R`. -/
theorem projector_integral_upper_bound {d : ℕ} [NeZero d] {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (R : ℝ) (hR : 0 < R)
    (μ : Measure V) [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    (G : V → ProjectiveProjector.CVec d) (hG : Measurable G)
    (hGNonzero : ∀ᵐ x ∂μ, G x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hOverlap : ∀ᵐ xy ∂μ.prod μ, ‖xy.1 - xy.2‖ ≤ R →
      (Matrix.trace (ProjectiveProjector.projector (G xy.1) *
        ProjectiveProjector.projector (G xy.2))).re ≤ unitGaussian (xy.1 - xy.2) + ε) :
    (∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re *
      (Matrix.trace (ProjectiveProjector.projector (G xy.1) *
        ProjectiveProjector.projector (G xy.2))).re ∂μ.prod μ) ≤
      (a 0).re * μ.real univ * (1 + ε * volume.real (ball (0 : V) R)) := by
  let P : V → FourierProjector.CMat d := fun x => ProjectiveProjector.projector (G x)
  have hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian :=
    Filter.Eventually.of_forall fun x => ProjectiveProjector.isHermitian_projector (G x)
  have hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1 :=
    hGNonzero.mono fun x hx => ProjectiveProjector.trace_projector (G x) hx
  have hUp := FourierTransfer.trace_integral_upper_bound
    (FourierScaling.dilate_hasNonnegativeFourier ha R hR) μ P hHerm hTrace
    (ProjectiveProjector.integrable_projector_apply μ hG) (envelope R ε)
    (envelope_integrable R ε μ) (Filter.Eventually.of_forall (envelope_nonneg R hε))
    (Filter.Eventually.of_forall fun xy => ProjectiveProjector.overlap_nonneg (G xy.1) (G xy.2))
    (hOverlap.mono fun xy ho hpos => by
      have hdist : ‖xy.1 - xy.2‖ < R := by
        by_contra hn
        exact (not_lt_of_ge (FourierScaling.dilate_nonpos_outside haSign R hR
          (xy.1 - xy.2) (le_of_not_gt hn))) hpos
      have hmem : xy.1 - xy.2 ∈ ball (0 : V) R := by
        simpa only [mem_ball, dist_zero_right] using hdist
      simpa only [envelope, BallAverages.ballIndicator, indicator_of_mem hmem, mul_one]
        using ho hdist.le)
  have hMass := mul_le_mul_of_nonneg_left (envelope_integral_le R hε μ hμ)
    (FourierPositive.origin_nonneg ha)
  simp only [FourierScaling.dilate_zero] at hUp
  simpa only [FourierScaling.dilate_apply, smul_zero, mul_assoc] using hUp.trans hMass

end
end SedenionicHopf.GaussianOverlap
