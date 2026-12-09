import SedenionicHopf.BargmannPairIntegral
import SedenionicHopf.BargmannSpectral
import SedenionicHopf.GaussianCorrelationConsequences
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gaussian correlation of the actual vector Bargmann integral

The finite vector is assembled from genuine scalar integrals of integrable
data on a bounded support. Fourier transformation commutes with the finite
sum by the previously proved spatial integrability. The first Gaussian
correlation identity is therefore a conclusion from the input hypotheses.
-/

namespace SedenionicHopf.BargmannCorrelation

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ}

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The literal vector correlation is the finite sum of integrated scalar pair kernels. -/
theorem correlation_eq_sum (cs : ComplexStructure V) (lam : ℝ)
    (μ : Measure V) [SigmaFinite μ] (g : V → Fin d → ℂ) (h x : V) :
    GaussianCorrelationConsequences.correlation cs lam (BargmannIntegral.vector cs μ g) h x =
      ∑ j, BargmannPairIntegral.integratedPair cs lam μ (fun w => g w j) (fun w => g w j) h x := by
  rw [GaussianCorrelationConsequences.correlation, ProjectiveProjector.hermitianProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [BargmannPairIntegral.integratedPair_eq]
  simp only [BargmannIntegral.vector, Complex.ofReal_mul]
  ring

theorem integrable_correlation (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Integrable (GaussianCorrelationConsequences.correlation cs lam
      (BargmannIntegral.vector cs μ g) h) := by
  rw [funext (correlation_eq_sum cs lam μ g h)]
  exact integrable_finset_sum Finset.univ (fun j _ =>
    BargmannPairIntegral.integrable_integratedPair cs hlam (hg j) (hg j) hT h)

theorem integrable_density (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (GaussianCorrelationConsequences.density lam (BargmannIntegral.vector cs μ g)) := by
  have h := (integrable_correlation cs hlam hg hT 0).re
  simpa only [GaussianCorrelationConsequences.correlation_zero, Complex.ofReal_re] using h

theorem fourier_correlation_eq_sum (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h ξ : V) :
    𝓕 (GaussianCorrelationConsequences.correlation cs lam (BargmannIntegral.vector cs μ g) h) ξ =
      ∑ j, 𝓕 (BargmannPairIntegral.integratedPair cs lam μ
        (fun w => g w j) (fun w => g w j) h) ξ := by
  rw [funext (correlation_eq_sum cs lam μ g h)]
  simp only [Real.fourierIntegral_eq, Finset.smul_sum]
  rw [integral_finset_sum]
  intro j hj
  exact (Real.fourierIntegral_convergent_iff ξ).2
    (BargmannPairIntegral.integrable_integratedPair cs hlam (hg j) (hg j) hT h)

/-- The transform of the actual correlation is its zero-displacement transform
multiplied by the explicitly calculated real exponential. -/
theorem fourier_correlation_shift (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h ξ : V) :
    𝓕 (GaussianCorrelationConsequences.correlation cs lam (BargmannIntegral.vector cs μ g) h) ξ =
      (Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) : ℂ) *
        𝓕 (GaussianCorrelationConsequences.correlation cs lam
          (BargmannIntegral.vector cs μ g) 0) ξ := by
  rw [fourier_correlation_eq_sum cs hlam hg hT,
    fourier_correlation_eq_sum cs hlam hg hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact BargmannPairIntegral.fourier_integratedPair_shift cs hlam (hg j) (hg j) hT h ξ

/-- The first identity of Lemma 20.9 for genuine vector Bargmann integrals.
Only bounded-support integrable input and a positive Gaussian parameter are assumed. -/
theorem fourier_correlation (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h ξ : V) :
    𝓕 (GaussianCorrelationConsequences.correlation cs lam (BargmannIntegral.vector cs μ g) h) ξ =
      GaussianCorrelationConsequences.deconvolved lam (BargmannIntegral.vector cs μ g) ξ *
        (Real.exp (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ) := by
  rw [fourier_correlation_shift cs hlam hg hT,
    funext (GaussianCorrelationConsequences.correlation_zero cs lam (BargmannIntegral.vector cs μ g))]
  unfold GaussianCorrelationConsequences.deconvolved
  have hs : Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2 =
      Real.pi * ‖ξ‖ ^ 2 / (2 * lam) +
        (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, cs.norm_J,
      Real.norm_eq_abs, abs_of_pos hlam]
    field_simp
    ring
  rw [hs, Real.exp_add, Complex.ofReal_mul]
  ring

/-- The deconvolved transform is the finite sum of the actual weighted scalar
pair transforms, an identity used to derive its integrability. -/
theorem deconvolved_eq_sum (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (ξ : V) :
    GaussianCorrelationConsequences.deconvolved lam (BargmannIntegral.vector cs μ g) ξ =
      ∑ j, (Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)) : ℂ) *
        𝓕 (BargmannPairIntegral.integratedPair cs lam μ
          (fun w => g w j) (fun w => g w j) 0) ξ := by
  unfold GaussianCorrelationConsequences.deconvolved
  rw [← funext (GaussianCorrelationConsequences.correlation_zero cs lam
      (BargmannIntegral.vector cs μ g)), fourier_correlation_eq_sum cs hlam hg hT,
    Finset.mul_sum]

theorem deconvolved_eq_sum_weighted (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (ξ : V) :
    GaussianCorrelationConsequences.deconvolved lam (BargmannIntegral.vector cs μ g) ξ =
      ∑ j, BargmannSpectral.weightedFourierPair cs lam μ
        (fun w => g w j) (fun w => g w j) ξ :=
  deconvolved_eq_sum cs hlam hg hT ξ

theorem integrable_fourier_correlation (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Integrable (𝓕 (GaussianCorrelationConsequences.correlation cs lam
      (BargmannIntegral.vector cs μ g) h)) := by
  rw [funext (fourier_correlation_eq_sum cs hlam hg hT h)]
  exact integrable_finset_sum Finset.univ (fun j _ =>
    BargmannSpectral.integrable_fourier_integratedPair cs hlam (hg j) (hg j) hT0 hT h)

theorem integrable_deconvolved (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (GaussianCorrelationConsequences.deconvolved lam (BargmannIntegral.vector cs μ g)) := by
  rw [funext (deconvolved_eq_sum_weighted cs hlam hg hT)]
  exact integrable_finset_sum Finset.univ (fun j _ =>
    BargmannSpectral.integrable_weightedFourierPair cs hlam (hg j) (hg j) hT0 hT)

/-- Square integrability of the actual deconvolved transform follows from the
Gaussian estimates for each coordinate pair and closure of `L²` under finite sums. -/
theorem integrable_norm_sq_deconvolved (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (fun ξ =>
      ‖GaussianCorrelationConsequences.deconvolved lam (BargmannIntegral.vector cs μ g) ξ‖ ^ 2) := by
  have hm (j : Fin d) : MemLp (BargmannSpectral.weightedFourierPair cs lam μ
      (fun w => g w j) (fun w => g w j)) 2 := by
    have hmeas := (BargmannSpectral.integrable_weightedFourierPair cs hlam
      (hg j) (hg j) hT0 hT).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hmeas).2
      (BargmannSpectral.integrable_norm_sq_weightedFourierPair cs hlam
        (hg j) (hg j) hT0 hT)
  have hsum := memLp_finset_sum Finset.univ (fun j _ => hm j)
  rw [funext (deconvolved_eq_sum_weighted cs hlam hg hT)]
  exact (memLp_two_iff_integrable_sq_norm hsum.1).1 hsum

/-- The second identity of Lemma 20.9 for actual Bargmann input.
All spatial and spectral integrability conditions are proved from that input. -/
theorem correlation_integral_eq (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    (∫ x, GaussianCorrelationConsequences.traceOverlap lam (BargmannIntegral.vector cs μ g)
      (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) =
      ∫ ξ, ‖GaussianCorrelationConsequences.deconvolved lam
          (BargmannIntegral.vector cs μ g) ξ‖ ^ 2 *
        Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) :=
  GaussianCorrelationConsequences.correlation_integral_eq cs hlam _ h
    (GaussianCorrelationConsequences.continuous_correlation cs lam
      (BargmannIntegral.continuous_vector cs hg hT0 hT) h)
    (integrable_correlation cs hlam hg hT h)
    (integrable_fourier_correlation cs hlam hg hT0 hT h)
    (fourier_correlation cs hlam hg hT h)

/-- The exact final estimate of Lemma 20.9, with only hypotheses on the genuine
Bargmann input and with neither a transform identity nor output integrability assumed. -/
theorem deconvolved_norm_sq_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → Fin d → ℂ}
    (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    (∫ ξ, ‖GaussianCorrelationConsequences.deconvolved lam
      (BargmannIntegral.vector cs μ g) ξ‖ ^ 2) ≤
      lam ^ n * (∫ x, GaussianCorrelationConsequences.density lam
        (BargmannIntegral.vector cs μ g) x) ^ 2 :=
  GaussianCorrelationConsequences.deconvolved_norm_sq_integral_le cs n hdim hlam
    (BargmannIntegral.continuous_vector cs hg hT0 hT)
    (integrable_density cs hlam hg hT)
    (integrable_norm_sq_deconvolved cs hlam hg hT0 hT)
    (GaussianCorrelationConsequences.continuous_correlation cs lam
      (BargmannIntegral.continuous_vector cs hg hT0 hT))
    (integrable_correlation cs hlam hg hT)
    (integrable_fourier_correlation cs hlam hg hT0 hT)
    (fourier_correlation cs hlam hg hT)

end
end SedenionicHopf.BargmannCorrelation
