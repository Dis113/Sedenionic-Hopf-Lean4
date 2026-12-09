import SedenionicHopf.BargmannPairIntegral
import SedenionicHopf.BargmannKernelBounds

/-!
# Spectral integrability of the actual Bargmann pair integrals

The uniform Gaussian estimate for the computed elementary transform is
integrated against the two actual input functions. In particular, removal
of half of the spectral Gaussian still leaves an integrable function and
an integrable squared modulus. These are proved conclusions, not analytic
hypotheses on the Bargmann output.
-/

namespace SedenionicHopf.BargmannSpectral

open MeasureTheory MeasureTheory.Measure Filter
open scoped RealInnerProductSpace ComplexConjugate FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Removal of the same spectral Gaussian as in the manuscript's `D`. -/
def weightedFourierPair (cs : ComplexStructure V) (lam : ℝ) (μ : Measure V)
    (g₁ g₂ : V → ℂ) (ξ : V) : ℂ :=
  (Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)) : ℂ) *
    𝓕 (BargmannPairIntegral.integratedPair cs lam μ g₁ g₂ 0) ξ

theorem norm_fourier_integratedPair_zero_le (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (ξ : V) :
    ‖𝓕 (BargmannPairIntegral.integratedPair cs lam μ g₁ g₂ 0) ξ‖ ≤
      BargmannKernelBounds.spectralBound lam T ξ *
        ((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ) := by
  rw [BargmannPairIntegral.fourier_integratedPair cs hlam hg₁ hg₂ hT]
  have hsp := FourierParameterIntegral.integrable_fourier_parameter_mul
    (μ := μ.prod μ)
    (k := fun uw : V × V => BargmannKernel.pairKernel cs lam 0 uw.1 uw.2)
    (g := BargmannPairIntegral.inputPair g₁ g₂)
    (BargmannPairIntegral.integrable_pair_product cs hlam hg₁ hg₂ hT (0 : V)) ξ
  have hinput := (BargmannPairIntegral.integrable_inputPair hg₁ hg₂).norm
  calc
    _ ≤ ∫ uw : V × V,
        ‖𝓕 (BargmannKernel.pairKernel cs lam 0 uw.1 uw.2) ξ *
          BargmannPairIntegral.inputPair g₁ g₂ uw‖ ∂μ.prod μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ uw : V × V, BargmannKernelBounds.spectralBound lam T ξ *
        ‖BargmannPairIntegral.inputPair g₁ g₂ uw‖ ∂μ.prod μ := by
      apply integral_mono_ae hsp.norm (hinput.const_mul _)
      have hU : ∀ᵐ uw : V × V ∂μ.prod μ, ‖uw.1‖ ≤ T := quasiMeasurePreserving_fst.ae hT
      have hW : ∀ᵐ uw : V × V ∂μ.prod μ, ‖uw.2‖ ≤ T := quasiMeasurePreserving_snd.ae hT
      filter_upwards [hU, hW] with uw hu hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (BargmannKernelBounds.norm_fourier_pairKernel_zero_le cs hlam hT0 hu hw ξ)
        (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simp only [BargmannPairIntegral.inputPair, norm_mul, RCLike.norm_conj]
      exact integral_prod_mul (μ := μ) (ν := μ) (fun w => ‖g₁ w‖) (fun w => ‖g₂ w‖)

theorem integrable_fourier_integratedPair_zero (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (𝓕 (BargmannPairIntegral.integratedPair cs lam μ g₁ g₂ 0)) := by
  apply ((BargmannKernelBounds.integrable_spectralBound hlam T).mul_const
    ((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ)).mono'
    (FourierPositive.continuous_transform
      (BargmannPairIntegral.integrable_integratedPair cs hlam hg₁ hg₂ hT 0)).aestronglyMeasurable
  exact Eventually.of_forall (norm_fourier_integratedPair_zero_le cs hlam hg₁ hg₂ hT0 hT)

theorem norm_weightedFourierPair_le (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (ξ : V) :
    ‖weightedFourierPair cs lam μ g₁ g₂ ξ‖ ≤
      (BargmannKernelBounds.spectralBound lam T ξ *
        Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam))) *
        ((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ) := by
  rw [weightedFourierPair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left
    (norm_fourier_integratedPair_zero_le cs hlam hg₁ hg₂ hT0 hT ξ)
    (Real.exp_nonneg (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem continuous_weightedFourierPair (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Continuous (weightedFourierPair cs lam μ g₁ g₂) := by
  have hcont := FourierPositive.continuous_transform
    (BargmannPairIntegral.integrable_integratedPair cs hlam hg₁ hg₂ hT 0)
  change Continuous (fun ξ => (Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)) : ℂ) *
    FourierPositive.transform volume
      (BargmannPairIntegral.integratedPair cs lam μ g₁ g₂ 0) ξ)
  fun_prop

theorem integrable_weightedFourierPair (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (weightedFourierPair cs lam μ g₁ g₂) := by
  apply ((BargmannKernelBounds.integrable_spectralBound_mul_exp hlam T).mul_const
    ((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ)).mono'
    (continuous_weightedFourierPair cs hlam hg₁ hg₂ hT).aestronglyMeasurable
  exact Eventually.of_forall (norm_weightedFourierPair_le cs hlam hg₁ hg₂ hT0 hT)

theorem integrable_norm_sq_weightedFourierPair (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (fun ξ => ‖weightedFourierPair cs lam μ g₁ g₂ ξ‖ ^ 2) := by
  apply ((BargmannKernelBounds.integrable_sq_spectralBound_mul_exp hlam T).mul_const
    (((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ) ^ 2)).mono'
    ((continuous_weightedFourierPair cs hlam hg₁ hg₂ hT).norm.pow 2).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := norm_weightedFourierPair_le cs hlam hg₁ hg₂ hT0 hT ξ
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The shift factor still leaves a genuine integrable spectral Gaussian. -/
theorem integrable_shifted_spectralBound (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) (T : ℝ) (h : V) :
    Integrable (fun ξ =>
      Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) *
        BargmannKernelBounds.spectralBound lam T ξ) := by
  have hi := (GaussianLinearSource.integrable_kernel
    (V := V) (lam := 3 / (4 * lam)) (by positivity) (cs.J h) 0).norm
  convert hi.const_mul (lam ^ (-(Module.finrank ℝ V : ℝ) / 2) *
    Real.exp (5 * Real.pi * T ^ 2 / lam) *
      Real.exp (-Real.pi * lam * ‖h‖ ^ 2 / 2)) using 1
  funext ξ
  rw [GaussianLinearSource.norm_kernel]
  unfold BargmannKernelBounds.spectralBound
  have he : Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) *
      Real.exp (-3 * Real.pi * ‖ξ‖ ^ 2 / (4 * lam)) =
    Real.exp (-Real.pi * lam * ‖h‖ ^ 2 / 2) *
      Real.exp (-(Real.pi * (3 / (4 * lam))) * ‖ξ‖ ^ 2 + Real.pi * ⟪ξ, cs.J h⟫) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (lam ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (5 * Real.pi * T ^ 2 / lam)) *
      (Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) *
        Real.exp (-3 * Real.pi * ‖ξ‖ ^ 2 / (4 * lam))) := by ring
    _ = _ := by rw [he]; ring

theorem integrable_fourier_integratedPair (cs : ComplexStructure V)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Integrable (𝓕 (BargmannPairIntegral.integratedPair cs lam μ g₁ g₂ h)) := by
  apply ((integrable_shifted_spectralBound cs hlam T h).mul_const
    ((∫ w, ‖g₁ w‖ ∂μ) * ∫ w, ‖g₂ w‖ ∂μ)).mono'
    (FourierPositive.continuous_transform
      (BargmannPairIntegral.integrable_integratedPair cs hlam hg₁ hg₂ hT h)).aestronglyMeasurable
  filter_upwards with ξ
  rw [FourierPositive.transform_volume,
    BargmannPairIntegral.fourier_integratedPair_shift cs hlam hg₁ hg₂ hT,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he := mul_le_mul_of_nonneg_left
    (norm_fourier_integratedPair_zero_le cs hlam hg₁ hg₂ hT0 hT ξ)
    (Real.exp_nonneg (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2))
  simpa only [mul_assoc] using he

end
end SedenionicHopf.BargmannSpectral
