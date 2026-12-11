import SedenionicHopf.BargmannInput
import SedenionicHopf.FourierPositive

/-!
# Reconstruction of a localized deconvolved transform

Fourier Fubini tests the first identity of Lemma 20.9 against the
multiplier times a second copy of the shifted Gaussian. The product of
the two Gaussians has displacement integral λ⁻ⁿ at each frequency.
-/

namespace SedenionicHopf.DualReconstruction

open MeasureTheory GaussianCorrelationConsequences BargmannInput EuclideanWirtinger
  FourierPositive
open scoped Real RealInnerProductSpace FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T ε lam : ℝ} {G : Source n → Source d} {a : Source n → ℝ}

local instance (T : ℝ) : SigmaFinite (BargmannLift.ballMeasure (V := Source n) T) := by
  unfold BargmannLift.ballMeasure
  infer_instance

private theorem inv_phase (g : Source n → ℂ) (z : Source n) :
    𝓕⁻ g z = ∫ ξ, phase z ξ * g ξ := by
  simp only [Real.fourierIntegralInv_eq, Circle.smul_def, smul_eq_mul, phase, real_inner_comm]

private theorem exchange {f g : Source n → ℂ} (hf : Integrable f) (hg : Integrable g)
    (z : Source n) :
    (∫ x, f x * 𝓕⁻ g (z - x)) = ∫ ξ, 𝓕 f ξ * (phase z ξ * g ξ) := by
  have hflip : (innerₗ (Source n)).flip = innerₗ (Source n) := by
    ext x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Source n))
    Real.continuous_fourierChar continuous_inner hf (integrable_phase_mul z hg)
  rw [hflip] at h
  change (∫ ξ, 𝓕 f ξ * (phase z ξ * g ξ)) =
    ∫ x, f x * 𝓕 (fun ξ => phase z ξ * g ξ) x at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  rw [inv_phase, ← transform_volume, transform_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  rw [phase_sub, phase_symm ξ x]
  ring

private def shifted (lam : ℝ) (ξ h : Source n) : ℝ :=
  Real.exp (-π * lam * ‖h + (1 / lam) • (ComplexStructure.canonical n).J ξ‖ ^ 2)

private theorem average (hl : 0 < lam) {b : Source n → ℂ} (hb : Integrable b) :
    Integrable (fun h => ∫ ξ, b ξ * (shifted lam ξ h : ℂ)) ∧
      (lam ^ n : ℝ) • (∫ h, ∫ ξ, b ξ * (shifted lam ξ h : ℂ)) = ∫ ξ, b ξ := by
  let g : Source n → ℝ := fun h => Real.exp (-π * lam * ‖h‖ ^ 2)
  let c : Source n → Source n := fun ξ => (1 / lam) • (ComplexStructure.canonical n).J ξ
  have hc : Measurable c :=
    (continuous_const.smul (ComplexStructure.canonical n).J.continuous).measurable
  have hg : Integrable g := by
    simpa only [g, neg_mul, zero_mul, add_zero] using
      GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := Source n)
        (mul_pos Real.pi_pos hl) 0
  have hs : MeasurePreserving (fun p : Source n × Source n => (p.1, p.2 + c p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (hc.comp measurable_fst))
      (Filter.Eventually.of_forall (fun ξ => map_add_right_eq_self volume (c ξ)))
  have hi : Integrable (fun p : Source n × Source n => b p.1 * (shifted lam p.1 p.2 : ℂ))
      (volume.prod volume) :=
    (hs.integrable_comp (hb.mul_prod hg.ofReal).aestronglyMeasurable).mpr (hb.mul_prod hg.ofReal)
  refine ⟨hi.integral_prod_right, ?_⟩
  have hm (ξ : Source n) : (∫ h, b ξ * (shifted lam ξ h : ℂ)) =
      (lam ^ n : ℝ)⁻¹ • b ξ := by
    rw [integral_const_mul, integral_complex_ofReal]
    have hv : (∫ h, shifted lam ξ h) = (lam ^ n)⁻¹ :=
      (integral_add_right_eq_self (μ := volume) g (c ξ)).trans
        (integral_gaussian n (BargmannInput.dim n) hl)
    rw [hv, Complex.real_smul, mul_comm]
  rw [← integral_integral_swap (f := fun ξ h => b ξ * (shifted lam ξ h : ℂ)) hi]
  simp_rw [hm, integral_smul, smul_inv_smul₀ (pow_ne_zero n hl.ne')]

private def symbol (a : Source n → ℝ) (lam : ℝ) (h ξ : Source n) : ℂ :=
  ((a ξ * Real.exp (-π * ‖ξ - lam • (ComplexStructure.canonical n).J h‖ ^ 2 / (2 * lam))
    : ℝ) : ℂ)

private theorem integrable_symbol (ha : Continuous a) (hc : HasCompactSupport a)
    (lam : ℝ) (h : Source n) : Integrable (symbol a lam h) := by
  let g := fun ξ : Source n =>
    Real.exp (-π * ‖ξ - lam • (ComplexStructure.canonical n).J h‖ ^ 2 / (2 * lam))
  have hg : Continuous g := by unfold g; fun_prop
  exact ((ha.mul hg).integrable_of_hasCompactSupport (hc.mul_right (f' := g))).ofReal

private theorem corr (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1) (h : Source n) :
    Integrable (correlation (ComplexStructure.canonical n) lam (field T G) h) :=
  BargmannCorrelation.integrable_correlation (ComplexStructure.canonical n) hl
    (BargmannLift.integrable_weightedInput (G := fun w j => G w j)
      (BargmannInput.integrable hg hε)) (BargmannLift.ae_norm_le_ball T) h

private def carrier (lam T : ℝ) (G : Source n → Source d) (a : Source n → ℝ)
    (z ξ : Source n) : ℂ :=
  phase z ξ * ((a ξ : ℂ) * deconvolved lam (field T G) ξ)

private theorem integrable_carrier (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1)
    (ha : Continuous a) (hc : HasCompactSupport a) (z : Source n) :
    Integrable (carrier lam T G a z) := by
  have hi : Integrable (density lam (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl
      (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  have hd : Continuous (deconvolved lam (field T G)) := by
    unfold deconvolved
    exact Continuous.mul (by fun_prop) (continuous_transform hi.ofReal)
  have hs : HasCompactSupport (fun ξ => (a ξ : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have haD := (Complex.continuous_ofReal.comp ha).mul hd
  exact integrable_phase_mul z (haD.integrable_of_hasCompactSupport
    (hs.mul_right (f' := deconvolved lam (field T G))))

private theorem slice_eq (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1)
    (ha : Continuous a) (hc : HasCompactSupport a) (z h : Source n) :
    (∫ x, correlation (ComplexStructure.canonical n) lam (field T G) h x *
      𝓕⁻ (symbol a lam h) (z - x)) = ∫ ξ, carrier lam T G a z ξ * (shifted lam ξ h : ℂ) := by
  rw [exchange (corr hl hg hε h) (integrable_symbol ha hc lam h)]
  apply integral_congr_ae
  filter_upwards with ξ
  let cs := ComplexStructure.canonical n
  have ht : 𝓕 (correlation cs lam (field T G) h) ξ =
      deconvolved lam (field T G) ξ * (Real.exp (-π * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ) :=
    Chapter20GaussianCorrelation.fourier_correlation cs hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε) h ξ
  have he : shifted lam ξ h =
      Real.exp (-π * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) ^ 2 := by
    rw [shifted, ← Real.exp_nat_mul, rotated_shift_norm_sq cs hl.ne']
    congr 1
    change -π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2 = _
    push_cast
    field_simp
    ring
  unfold cs at ht he
  rw [ht, carrier, he, symbol, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The tested correlation is integrable in the displacement variable. -/
theorem integrable_reconstruction (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1)
    {a : Source n → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) (z : Source n) :
    let cs := ComplexStructure.canonical n
    let F := field T G
    Integrable (fun h => ∫ x, correlation cs lam F h x *
      𝓕⁻ (fun ξ => ((a ξ * Real.exp (-π * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℝ) : ℂ))
        (z - x)) := by
  apply (average hl (integrable_carrier hl hg hε ha hc z)).1.congr
  filter_upwards with h
  exact (slice_eq hl hg hε ha hc z h).symm

/-- Exact inverse Fourier reconstruction for a compactly supported multiplier. -/
theorem reconstruct (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1)
    {a : Source n → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) (z : Source n) :
    let cs := ComplexStructure.canonical n
    let F := field T G
    𝓕⁻ (fun ξ => (a ξ : ℂ) * deconvolved lam F ξ) z =
      (lam ^ n : ℝ) • ∫ h, ∫ x, correlation cs lam F h x *
        𝓕⁻ (fun ξ => ((a ξ * Real.exp (-π * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℝ) : ℂ))
          (z - x) := by
  dsimp only
  rw [inv_phase]
  refine (average hl (integrable_carrier hl hg hε ha hc z)).2.symm.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with h
  exact (slice_eq hl hg hε ha hc z h).symm

end
end SedenionicHopf.DualReconstruction
