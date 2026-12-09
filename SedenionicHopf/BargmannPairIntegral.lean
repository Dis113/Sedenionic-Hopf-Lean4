import SedenionicHopf.BargmannKernel
import SedenionicHopf.BargmannIntegral
import SedenionicHopf.FourierParameterIntegral

/-!
# Integrating the elementary Bargmann pair kernel

Absolute Gaussian majorants justify Fourier/Fubini for the actual pair
of Bargmann integrals with arbitrary integrable input on a bounded set.
-/

namespace SedenionicHopf.BargmannPairIntegral

open MeasureTheory MeasureTheory.Measure Filter
open scoped RealInnerProductSpace ComplexConjugate FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The parameter weight in the product of two genuine Bargmann integrals. -/
def inputPair (g₁ g₂ : V → ℂ) (uw : V × V) : ℂ := conj (g₁ uw.1) * g₂ uw.2

/-- The integrated elementary kernel; no transform identity enters its definition. -/
def integratedPair (cs : ComplexStructure V) (lam : ℝ) (μ : Measure V)
    (g₁ g₂ : V → ℂ) (h x : V) : ℂ :=
  ∫ uw : V × V, BargmannKernel.pairKernel cs lam h uw.1 uw.2 x *
    inputPair g₁ g₂ uw ∂μ.prod μ

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The integrated kernel is precisely the phase-weighted product of the actual integrals. -/
theorem integratedPair_eq (cs : ComplexStructure V) (lam : ℝ) (μ : Measure V)
    [SigmaFinite μ] (g₁ g₂ : V → ℂ) (h x : V) :
    integratedPair cs lam μ g₁ g₂ h x =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (lam : ℂ) * (⟪x, cs.J h⟫ : ℂ) -
        ((Real.pi * lam : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2 + (‖h‖ : ℂ) ^ 2 / 4)) *
      conj (BargmannIntegral.scalar cs μ g₁ (x - (1 / 2 : ℝ) • h)) *
        BargmannIntegral.scalar cs μ g₂ (x + (1 / 2 : ℝ) • h) := by
  rw [mul_assoc, BargmannIntegral.scalar_product_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with uw
  simp only [integratedPair, BargmannKernel.pairKernel, inputPair, BargmannIntegral.coherent]
  ring

omit [FiniteDimensional ℝ V] in
theorem continuous_integratedPair (cs : ComplexStructure V) (lam : ℝ)
    {μ : Measure V} [SigmaFinite μ] {g₁ g₂ : V → ℂ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Continuous (integratedPair cs lam μ g₁ g₂ h) := by
  simp_rw [funext (integratedPair_eq cs lam μ g₁ g₂ h)]
  have hg₁c := BargmannIntegral.continuous_scalar cs hg₁ hT0 hT
  have hg₂c := BargmannIntegral.continuous_scalar cs hg₂ hT0 hT
  have hconj : Continuous (fun x => conj
      (BargmannIntegral.scalar cs μ g₁ (x - (1 / 2 : ℝ) • h))) :=
    continuous_star.comp (hg₁c.comp (continuous_id.sub continuous_const))
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A spatial Gaussian dominates the kernel uniformly over both bounded input variables. -/
theorem norm_pairKernel_le (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} (h u w x : V) (hu : ‖u‖ ≤ T) (hw : ‖w‖ ≤ T) :
    ‖BargmannKernel.pairKernel cs lam h u w x‖ ≤
      Real.exp (Real.pi * T * ‖h‖) *
        Real.exp (-(Real.pi * lam) * ‖x‖ ^ 2 + (2 * Real.pi * T) * ‖x‖) := by
  have hA : ‖u + w‖ ≤ 2 * T := (norm_add_le u w).trans (by linarith)
  have hB : ‖w - u‖ ≤ 2 * T := (norm_sub_le w u).trans (by linarith)
  have h₁ := (real_inner_le_norm x (u + w)).trans
    (mul_le_mul_of_nonneg_left hA (norm_nonneg x))
  have h₂ := (real_inner_le_norm h (w - u)).trans
    (mul_le_mul_of_nonneg_left hB (norm_nonneg h))
  have hs : ⟪x - (1 / 2 : ℝ) • h, u⟫ + ⟪x + (1 / 2 : ℝ) • h, w⟫ ≤
      2 * T * ‖x‖ + T * ‖h‖ := by
    simp only [inner_add_right, inner_sub_right] at h₁ h₂
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    linarith
  rw [BargmannKernel.norm_pairKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  have hh : 0 ≤ Real.pi * lam * ‖h‖ ^ 2 := by positivity
  nlinarith

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem integrable_inputPair {μ : Measure V} [SigmaFinite μ]
    {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ) :
    Integrable (inputPair g₁ g₂) (μ.prod μ) := by
  apply (hg₁.norm.mul_prod hg₂.norm).mono'
    ((continuous_star.comp_aestronglyMeasurable hg₁.aestronglyMeasurable.fst).mul
      hg₂.aestronglyMeasurable.snd)
  filter_upwards with uw
  simp [inputPair]

/-- The full spatial/input product is absolutely integrable before applying Fubini. -/
theorem integrable_pair_product (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g₁ g₂ : V → ℂ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Integrable (fun p : V × (V × V) =>
      BargmannKernel.pairKernel cs lam h p.2.1 p.2.2 p.1 * inputPair g₁ g₂ p.2)
      (volume.prod (μ.prod μ)) := by
  have hsp := (GaussianLinearSource.integrable_exp_neg_sq_add_norm
    (V := V) (mul_pos Real.pi_pos hlam) (2 * Real.pi * T)).const_mul
      (Real.exp (Real.pi * T * ‖h‖))
  have hinput := hg₁.norm.mul_prod hg₂.norm
  apply (hsp.mul_prod hinput).mono'
    ((BargmannKernel.continuous_pairKernel cs lam h).aestronglyMeasurable.mul
      (integrable_inputPair hg₁ hg₂).aestronglyMeasurable.snd)
  have hU : ∀ᵐ uw : V × V ∂μ.prod μ, ‖uw.1‖ ≤ T := quasiMeasurePreserving_fst.ae hT
  have hW : ∀ᵐ uw : V × V ∂μ.prod μ, ‖uw.2‖ ≤ T := quasiMeasurePreserving_snd.ae hT
  filter_upwards [quasiMeasurePreserving_snd.ae (hU.and hW)] with p hp
  change ‖BargmannKernel.pairKernel cs lam h p.2.1 p.2.2 p.1 * inputPair g₁ g₂ p.2‖ ≤ _
  simp only [norm_mul, inputPair, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right
    (norm_pairKernel_le cs hlam h _ _ _ hp.1 hp.2)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem integrable_integratedPair (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g₁ g₂ : V → ℂ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h : V) :
    Integrable (integratedPair cs lam μ g₁ g₂ h) :=
  FourierParameterIntegral.integrable_integral_mul
    (integrable_pair_product cs hlam hg₁ hg₂ hT h)

/-- The actual Fourier transform is obtained by integrating the proven pair transforms. -/
theorem fourier_integratedPair (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g₁ g₂ : V → ℂ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h ξ : V) :
    𝓕 (integratedPair cs lam μ g₁ g₂ h) ξ =
      ∫ uw : V × V, 𝓕 (BargmannKernel.pairKernel cs lam h uw.1 uw.2) ξ *
        inputPair g₁ g₂ uw ∂μ.prod μ :=
  FourierParameterIntegral.fourier_integral_mul
    (integrable_pair_product cs hlam hg₁ hg₂ hT h) ξ

/-- The first Gaussian correlation identity at the level of two actual coordinate integrals. -/
theorem fourier_integratedPair_shift (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g₁ g₂ : V → ℂ}
    (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (h ξ : V) :
    𝓕 (integratedPair cs lam μ g₁ g₂ h) ξ =
      (Real.exp (Real.pi * ⟪ξ, cs.J h⟫ - Real.pi * lam * ‖h‖ ^ 2 / 2) : ℂ) *
        𝓕 (integratedPair cs lam μ g₁ g₂ 0) ξ := by
  rw [fourier_integratedPair cs hlam hg₁ hg₂ hT,
    fourier_integratedPair cs hlam hg₁ hg₂ hT, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with uw
  rw [BargmannKernel.fourier_pairKernel_shift cs hlam]
  ring

end
end SedenionicHopf.BargmannPairIntegral
