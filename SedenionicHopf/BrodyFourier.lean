import SedenionicHopf.BrodyTrace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive Fourier kernels on the plane

With mathlib's Fourier convention (frequencies in cycles per unit length),
a nonnegative real Fourier density represents the real part of the original
kernel as a positive mixture of cosines of phase differences.
-/

open MeasureTheory
open scoped Real InnerProductSpace FourierTransform

namespace SedenionicHopf.Brody

abbrev FrequencyPlane := EuclideanSpace ℝ (Fin 2)

/-- Spectral measure with Lebesgue density `g`. -/
noncomputable def frequencyMeasure (g : FrequencyPlane → ℝ) : Measure FrequencyPlane :=
  volume.withDensity (fun w => ENNReal.ofReal (g w))

theorem frequencyMeasure_finite {g : FrequencyPlane → ℝ} (hg : Integrable g) :
    IsFiniteMeasure (frequencyMeasure g) :=
  isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral

/-- The inversion step used by the positive Fourier test in Theorem 20.5. -/
theorem fourier_cosine_representation {a : FrequencyPlane → ℂ} {g : FrequencyPlane → ℝ}
    (ha : Continuous a) (hai : Integrable a) (hg : Integrable g)
    (hpos : ∀ w, 0 ≤ g w) (hhat : ∀ w, 𝓕 a w = (g w : ℂ))
    (x y : FrequencyPlane) :
    (a (x - y)).re = ∫ w, Real.cos (2 * π * ⟪w, x⟫_ℝ - 2 * π * ⟪w, y⟫_ℝ)
      ∂frequencyMeasure g := by
  have heq : 𝓕 a = fun w => (g w : ℂ) := funext hhat
  have hgi : Integrable (fun w => (g w : ℂ)) := hg.ofReal
  have hhatInt : Integrable (𝓕 a) := by
    rw [heq]
    exact hgi
  have hint := (Real.fourierIntegral_convergent_iff (f := fun w => (g w : ℂ)) (-(x-y))).2 hgi
  simp only [inner_neg_right, neg_neg] at hint
  rw [← hai.fourier_inversion hhatInt (ha.continuousAt (x := x-y)),
    Real.fourierIntegralInv_eq, heq]
  change @RCLike.re ℂ _ _ = _
  rw [← integral_re hint]
  rw [frequencyMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with w
  change ((↑(Real.fourierChar ⟪w, x-y⟫_ℝ) : ℂ) * ↑(g w)).re = _
  calc
    _ = Real.cos (2 * π * ⟪w, x - y⟫_ℝ) * g w := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re]
    _ = _ := by
      rw [inner_sub_right, mul_sub, ENNReal.toReal_ofReal (hpos w), smul_eq_mul, mul_comm]

/-- A window trace bound directly from the Fourier transform of the test.
The continuous map `p` includes the choice of scaled planar coordinates. -/
theorem fourier_trace_lower_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : C(X, FrequencyPlane))
    {a : FrequencyPlane → ℂ} {g : FrequencyPlane → ℝ}
    (ha : Continuous a) (hai : Integrable a) (hg : Integrable g)
    (hpos : ∀ w, 0 ≤ g w) (hhat : ∀ w, 𝓕 a w = (g w : ℂ))
    {d : ℕ} (hd : 0 < d) (re im : Fin d → Fin d → C(X, ℝ))
    (htrace : ∑ i, re i i = 1) :
    (∫ z : X × X, (a (p z.1 - p z.2)).re ∂μ.prod μ) / d ≤
      ∫ z : X × X, (a (p z.1 - p z.2)).re * ∑ i, ∑ j,
        (re i j z.1 * re i j z.2 + im i j z.1 * im i j z.2) ∂μ.prod μ := by
  letI : IsFiniteMeasure (frequencyMeasure g) := frequencyMeasure_finite hg
  let θ : FrequencyPlane → C(X, ℝ) :=
    fun w => ⟨fun x => 2 * π * ⟪w, p x⟫_ℝ, by fun_prop⟩
  let K : C(X × X, ℝ) := ⟨fun z => (a (p z.1 - p z.2)).re, by fun_prop⟩
  refine spectral_trace_lower_bound μ (frequencyMeasure g) θ K ?_ ?_ hd re im htrace
  · change Measurable (fun t : X × FrequencyPlane => 2 * π * ⟪t.2, p t.1⟫_ℝ)
    exact (show Continuous (fun t : X × FrequencyPlane => 2 * π * ⟪t.2, p t.1⟫_ℝ) by
      fun_prop).measurable
  · intro z
    exact fourier_cosine_representation ha hai hg hpos hhat (p z.1) (p z.2)

end SedenionicHopf.Brody
