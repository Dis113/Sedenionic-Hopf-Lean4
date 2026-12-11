import SedenionicHopf.Tube
import SedenionicHopf.FourierPositive

/-!
# Inverting the shifted Gaussian factor on a cap in any dimension
-/

namespace SedenionicHopf.TubeKernelReconstruction

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Tube FourierPositive
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T ε l : ℝ}

local instance (T : ℝ) : SigmaFinite (BargmannLift.ballMeasure (V := Source n) T) := by
  unfold BargmannLift.ballMeasure
  infer_instance

theorem continuous_D (hl : 0 < l) (hg : Good T ε G) (hε : ε ≤ 1) :
    Continuous (deconvolved l (field T G)) := by
  have hi : Integrable (density l (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl
      (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  unfold deconvolved
  exact Continuous.mul (by fun_prop) (continuous_transform hi.ofReal)

theorem continuous_wave {f m : Source n → ℂ} (hf : Continuous f) (hm : Continuous m)
    (hc : HasCompactSupport m) : Continuous (wave f m) := by
  have hi : Integrable (fun ξ => m ξ * f ξ) := (hm.mul hf).integrable_of_hasCompactSupport (hc.mul_right (f' := f))
  have he : wave f m = fun x => 𝓕 (fun ξ => m ξ * f ξ) (-x) :=
    funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)
  rw [he]
  exact (continuous_transform hi).comp continuous_neg

private theorem inverse (g : Source n → ℂ) (z : Source n) :
    𝓕⁻ g z = ∫ ξ, phase z ξ * g ξ := by
  simp only [Real.fourierIntegralInv_eq, Circle.smul_def, smul_eq_mul, phase, real_inner_comm]

private theorem exchange {f g : Source n → ℂ} (hf : Integrable f) (hg : Integrable g)
    (z : Source n) :
    (∫ x, f x * 𝓕⁻ g (z - x)) = 𝓕⁻ (fun ξ => g ξ * 𝓕 f ξ) z := by
  have hflip : (innerₗ (Source n)).flip = innerₗ (Source n) := by
    ext x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Source n))
    Real.continuous_fourierChar continuous_inner hf (integrable_phase_mul z hg)
  rw [hflip] at h
  change (∫ ξ, 𝓕 f ξ * (phase z ξ * g ξ)) =
    ∫ x, f x * 𝓕 (fun ξ => phase z ξ * g ξ) x at h
  rw [inverse _ z]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [inverse, ← transform_volume, transform_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    rw [phase_sub, phase_symm ξ x]
    ring
  · apply integral_congr_ae
    filter_upwards with ξ
    ring

/-- Recenter the correlation at its first endpoint. The growing factor
in the multiplier cancels the Fourier Gaussian exactly. -/
theorem reconstruct (hl : 0 < l) (hg : Good T ε G) (hε : ε ≤ 1)
    {m : Source n → ℂ} (hm : Continuous m) (hc : HasCompactSupport m)
    (x h : Source n) :
    wave (deconvolved l (field T G)) m x =
      ∫ z, correlation (ComplexStructure.canonical n) l (field T G) h (z - (1/2:ℝ) • h) *
        𝓕⁻ (tilted l h m) (x + (1/2:ℝ) • h - z) := by
  let cs := ComplexStructure.canonical n
  let k := correlation cs l (field T G) h
  have hi : Integrable k :=
    BargmannCorrelation.integrable_correlation cs hl
      (BargmannLift.integrable_weightedInput (G := fun w j => G w j)
        (BargmannInput.integrable hg hε)) (BargmannLift.ae_norm_le_ball T) h
  have ht : Continuous (tilted l h m) := by unfold tilted; fun_prop
  have hj : Integrable (tilted l h m) := ht.integrable_of_hasCompactSupport (hc.mul_right
    (f' := fun ξ => (Real.exp (π*‖ξ-l • J h‖^2/(2*l)) : ℂ)))
  have he : (fun ξ => tilted l h m ξ * 𝓕 k ξ) =
      (fun ξ => m ξ * deconvolved l (field T G) ξ) := by
    funext ξ
    have hfour : 𝓕 k ξ = deconvolved l (field T G) ξ *
        (Real.exp (-π*‖ξ-l • J h‖^2/(2*l)) : ℂ) :=
      Chapter20GaussianCorrelation.fourier_correlation cs hl (G := fun w j => G w j)
        (BargmannInput.integrable hg hε) h ξ
    rw [tilted,hfour,mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add,
      show π*‖ξ-l • J h‖^2/(2*l) + -π*‖ξ-l • J h‖^2/(2*l) = 0 by ring,
      Real.exp_zero,Complex.ofReal_one,mul_one]
  rw [wave, ← he, ← exchange hi hj x, ← integral_sub_right_eq_self
    (μ := volume) (fun z => k z * 𝓕⁻ (tilted l h m) (x-z)) ((1/2:ℝ) • h)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show x - (z - (1/2:ℝ) • h) = x + (1/2:ℝ) • h - z by abel]

/-- Weighted Cauchy–Schwarz with an upper bound for the weight mass.
The extra one avoids division by a possibly vanishing integral. -/
theorem weighted {P q : Source n → ℝ} {f : Source n → ℂ} {M A : ℝ}
    (hM : 0 ≤ M) (hi : Integrable P) (hp : ∀ z, 0 ≤ P z) (hm : (∫ z, P z) ≤ M)
    (hq : Integrable fun z => P z * q z)
    (hf : ∀ z, ‖f z‖ ≤ A * P z * Real.sqrt (q z)) (hn : ∀ z, 0 ≤ q z) :
    ‖∫ z, f z‖^2 ≤ ((M+1)*A)^2 * ∫ z, P z * q z := by
  let u := ‖∫ z, f z‖
  let b := (M+1)*A
  have hu : 0 ≤ u := norm_nonneg _
  have hF : 0 ≤ 2*(M+1)*u := by positivity
  have h : ‖∫ z, (2*(M+1)*u) • f z‖ ≤ ∫ z, u^2 * P z + b^2 * (P z * q z) := by
    refine norm_integral_le_of_norm_le ((hi.const_mul _).add (hq.const_mul _)) ?_
    filter_upwards with z
    rw [norm_smul,Real.norm_of_nonneg hF]
    refine (mul_le_mul_of_nonneg_left (hf z) hF).trans ?_
    have hh := mul_nonneg (hp z) (sq_nonneg (u-b*Real.sqrt (q z)))
    rw [sub_sq,mul_pow,Real.sq_sqrt (hn z)] at hh
    unfold b at *
    linarith only [hh]
  rw [integral_smul, norm_smul, Real.norm_of_nonneg hF, integral_add (hi.const_mul _)
    (hq.const_mul _), integral_const_mul, integral_const_mul] at h
  change 2*(M+1)*u*u ≤ u^2 * _ + b^2 * _ at h
  change u^2 ≤ b^2 * _
  linarith only [h, mul_le_mul_of_nonneg_left hm (sq_nonneg u),
    mul_nonneg (show 0 ≤ M+1 by positivity) (sq_nonneg u)]

end
end SedenionicHopf.TubeKernelReconstruction
