import SedenionicHopf.BargmannLift
import SedenionicHopf.BargmannCorrelation
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Lemma 20.9 for the literal Bargmann lift

The source is the actual ball integral
`F(z) = ∫ w in ball 0 T, exp(π h(z,w)) G(w) exp(-π‖w‖²)`.
The matrix, trace density, phased correlation and deconvolved transform are
the actual definitions in `GaussianCorrelationConsequences`.

The hypotheses concern only integrable input, its domain, the positive
Gaussian parameter and the real source dimension. Both Fourier identities,
all required integrability and the sharp total integral estimate are
conclusions. The final window estimate supplies an explicit constant for
the contextual `O(Vwindow²)`.
-/

namespace SedenionicHopf.Chapter20GaussianCorrelation

open MeasureTheory
open GaussianCorrelationConsequences
open scoped FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {d : ℕ}

local instance (T : ℝ) : SigmaFinite (BargmannLift.ballMeasure (V := V) T) := by
  unfold BargmannLift.ballMeasure
  infer_instance

/-- Integrability of the actual weighted trace is obtained from the input. -/
theorem integrable_density (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) :
    Integrable (density lam (BargmannLift.lift cs T G)) := by
  exact BargmannCorrelation.integrable_density cs hlam
    (BargmannLift.integrable_weightedInput hG) (BargmannLift.ae_norm_le_ball T)

/-- The first Gaussian correlation identity of Lemma 20.9. -/
theorem fourier_correlation (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (h ξ : V) :
    𝓕 (correlation cs lam (BargmannLift.lift cs T G) h) ξ =
      deconvolved lam (BargmannLift.lift cs T G) ξ *
        (Real.exp (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ) := by
  exact BargmannCorrelation.fourier_correlation cs hlam
    (BargmannLift.integrable_weightedInput hG) (BargmannLift.ae_norm_le_ball T) h ξ

/-- The deconvolved transform is genuinely square integrable. -/
theorem integrable_norm_sq_deconvolved (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    Integrable (fun ξ => ‖deconvolved lam (BargmannLift.lift cs T G) ξ‖ ^ 2) := by
  exact BargmannCorrelation.integrable_norm_sq_deconvolved cs hlam
    (BargmannLift.integrable_weightedInput hG) hT0 (BargmannLift.ae_norm_le_ball T)

/-- The second identity, as equality of the actual real trace integrals. -/
theorem correlation_integral_eq (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T))
    (hT0 : 0 ≤ T) (h : V) :
    (∫ x, traceOverlap lam (BargmannLift.lift cs T G)
      (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) =
      ∫ ξ, ‖deconvolved lam (BargmannLift.lift cs T G) ξ‖ ^ 2 *
        Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) := by
  exact BargmannCorrelation.correlation_integral_eq cs hlam
    (BargmannLift.integrable_weightedInput hG) hT0 (BargmannLift.ae_norm_le_ball T) h

/-- The same identity with the literal complex matrix trace appearing in the manuscript. -/
theorem complex_trace_integral_eq (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T))
    (hT0 : 0 ≤ T) (h : V) :
    (∫ x, Matrix.trace
      (matrixField lam (BargmannLift.lift cs T G) (x + (1 / 2 : ℝ) • h) *
        matrixField lam (BargmannLift.lift cs T G) (x - (1 / 2 : ℝ) • h))) =
      ((∫ ξ, ‖deconvolved lam (BargmannLift.lift cs T G) ξ‖ ^ 2 *
        Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℝ) : ℂ) := by
  simp_rw [trace_matrixField_mul]
  rw [integral_complex_ofReal, correlation_integral_eq cs hlam hG hT0 h]

/-- The sharp total integral inequality of Lemma 20.9 for the actual lift. -/
theorem deconvolved_norm_sq_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    (∫ ξ, ‖deconvolved lam (BargmannLift.lift cs T G) ξ‖ ^ 2) ≤
      lam ^ n * (∫ x, density lam (BargmannLift.lift cs T G) x) ^ 2 := by
  exact BargmannCorrelation.deconvolved_norm_sq_integral_le cs n hdim hlam
    (BargmannLift.integrable_weightedInput hG) hT0 (BargmannLift.ae_norm_le_ball T)

/-- The complete Gaussian correlation lemma, including actual integrability of its two masses. -/
theorem lemma_20_9 (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    let F := BargmannLift.lift cs T G
    Integrable (density lam F) ∧
      Integrable (fun ξ => ‖deconvolved lam F ξ‖ ^ 2) ∧
      (∀ h ξ, 𝓕 (correlation cs lam F h) ξ = deconvolved lam F ξ *
        (Real.exp (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ)) ∧
      (∀ h, (∫ x, Matrix.trace (matrixField lam F (x + (1 / 2 : ℝ) • h) *
          matrixField lam F (x - (1 / 2 : ℝ) • h))) =
        ((∫ ξ, ‖deconvolved lam F ξ‖ ^ 2 *
          Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℝ) : ℂ)) ∧
      (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) ≤ lam ^ n * (∫ x, density lam F x) ^ 2 :=
  ⟨integrable_density cs hlam hG, integrable_norm_sq_deconvolved cs hlam hG hT0,
    fourier_correlation cs hlam hG, complex_trace_integral_eq cs hlam hG hT0,
    deconvolved_norm_sq_integral_le cs n hdim hlam hG hT0⟩

local instance complexEuclideanMeasurableSpace (n : ℕ) :
    MeasurableSpace (EuclideanSpace ℂ (Fin n)) := borel _

local instance complexEuclideanBorelSpace (n : ℕ) :
    BorelSpace (EuclideanSpace ℂ (Fin n)) := ⟨rfl⟩

/-- The paper's literal source `ℂⁿ`, with its existing Euclidean structure and `Jz = iz`. -/
theorem lemma_20_9_complex (n : ℕ) {lam T : ℝ} (hlam : 0 < lam)
    {G : EuclideanSpace ℂ (Fin n) → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    let cs := ComplexStructure.canonical n
    let F := BargmannLift.lift cs T G
    Integrable (density lam F) ∧
      Integrable (fun ξ => ‖deconvolved lam F ξ‖ ^ 2) ∧
      (∀ h ξ, 𝓕 (correlation cs lam F h) ξ = deconvolved lam F ξ *
        (Real.exp (-Real.pi * ‖ξ - lam • (Complex.I • h)‖ ^ 2 / (2 * lam)) : ℂ)) ∧
      (∀ h, (∫ x, Matrix.trace (matrixField lam F (x + (1 / 2 : ℝ) • h) *
          matrixField lam F (x - (1 / 2 : ℝ) • h))) =
        ((∫ ξ, ‖deconvolved lam F ξ‖ ^ 2 *
          Real.exp (-Real.pi * lam * ‖h + (1 / lam) • (Complex.I • ξ)‖ ^ 2) : ℝ) : ℂ)) ∧
      (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) ≤ lam ^ n * (∫ x, density lam F x) ^ 2 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  simpa only [ComplexStructure.canonical_J_apply] using
    lemma_20_9 (ComplexStructure.canonical n) n hdim hlam hG hT0

/-- The explicit `O(Vwindow²)` bound, now for the actual deconvolved transform. -/
theorem window_deconvolved_norm_sq_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M S : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T)
    (hM0 : 0 ≤ M) (hM : ∀ᵐ w ∂BargmannLift.ballMeasure T,
      ‖BargmannLift.toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    (hS : 1 ≤ S) :
    (∫ ξ, ‖deconvolved (1 + (S ^ 2)⁻¹) (BargmannLift.lift cs T G) ξ‖ ^ 2) ≤
      (128 : ℝ) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
  exact (deconvolved_norm_sq_integral_le cs n hdim (by positivity) hG hT0).trans
    (BargmannLift.window_squared_mass_le cs n hdim hG hM0 hM hS)

end
end SedenionicHopf.Chapter20GaussianCorrelation
