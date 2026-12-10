import SedenionicHopf.BargmannLinearization

/-!
# Fourier error of the trace density

Compare the actual Fourier integrals of the trace density and the
window. The first-order term costs ε and all higher-order terms and
tails contribute the error from the Gaussian linearization.
-/

namespace SedenionicHopf.GaussianDensityDifference

open MeasureTheory Metric EuclideanWirtinger BargmannLift ControlledHolomorphicGauge
  GaussianCorrelationConsequences GaussianWindowNorms GaussianCutoff BargmannInput
  BargmannLinearization
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T S ε : ℝ}

local instance (T : ℝ) : SigmaFinite (ballMeasure (V := Source n) T) := by
  unfold ballMeasure
  infer_instance

/-- The cutoff potential costs at most ε on the entire space. -/
theorem cutoff_bound (hT : 0 < T) (hg : Good T ε G) (h0 : 0 ≤ ε) (x : Source n) :
    |theta T x * potentialError G x| ≤ ε := by
  by_cases hx : x ∈ ball (0 : Source n) (T / 3)
  · rw [abs_mul, abs_of_nonneg (theta_nonneg T x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (theta_le_one _ _)).trans
      (hg.2.2 x (ball_subset_ball (by linarith) hx))
  · rwa [theta_eq_zero hT hx, zero_mul, abs_zero]

theorem pointwise (hS : 0 < S) (hT : 0 < T) (hg : Good T ε G) (h0 : 0 ≤ ε)
    (hε : ε ≤ 1) (x : Source n) :
    |traceDensity T S G x - W S x| ≤
      (errorBound n T S ε + ε) * Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2)) := by
  have hr : |remainder T S G x| ≤
      errorBound n T S ε * Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2)) :=
    combine hS hT (by unfold decayCoeff; positivity) (by unfold coarse; positivity)
      (inner_bound hT hg hε S) (global_bound hT hg hε S) x
  have hw : W S x ≤ Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hn : -π * ‖x‖ ^ 2 / S ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)
    linarith only [hn, show -π * ‖x‖ ^ 2 / (2 * S ^ 2) =
      (-π * ‖x‖ ^ 2 / S ^ 2) / 2 by ring]
  rw [show traceDensity T S G x - W S x =
    remainder T S G x + W S x * (theta T x * potentialError G x) by
      rw [remainder, sub_add_cancel], add_mul]
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul, abs_of_pos (show 0 < W S x from Real.exp_pos _), mul_comm]
  exact mul_le_mul (cutoff_bound hT hg h0 x) hw (Real.exp_pos _).le h0

private theorem parseval_sub {f g : Source n → ℂ} (hc : Continuous (fun x => f x - g x))
    (hf : Integrable f) (hg : Integrable g) (hf' : Integrable (𝓕 f)) (hg' : Integrable (𝓕 g)) :
    Integrable (fun ξ => ‖𝓕 f ξ - 𝓕 g ξ‖ ^ 2) ∧
    (∫ ξ, ‖𝓕 f ξ - 𝓕 g ξ‖ ^ 2) = ∫ x, ‖f x - g x‖ ^ 2 := by
  have he (ξ : Source n) : 𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
    rw [Real.fourierIntegral_eq]
    simp_rw [smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
      ((Real.fourierIntegral_convergent_iff ξ).2 hg)
  have hi : Integrable (𝓕 (fun x => f x - g x)) := by
    rw [funext he]
    exact hf'.sub hg'
  simp_rw [← he]
  exact ⟨ParsevalL1.integrable_fourier_norm_sq (hf.sub hg) hi,
    (ParsevalL1.integral_norm_sq_eq hc (hf.sub hg) hi).symm⟩

theorem integrable_fourier_window (n : ℕ) (hS : 0 < S) :
    Integrable (𝓕 (fun x : Source n => (W S x : ℂ))) := by
  have he (x : Source n) : -π * ‖x‖ ^ 2 / S ^ 2 = -(π / S ^ 2) * ‖x‖ ^ 2 := by ring
  simp_rw [W, he]
  exact FourierPositive.fourier_integrable
    (GaussianSchwartz.gaussianSchwartz (V := Source n) (π / S ^ 2) (by positivity))

theorem integrable_fourier_density (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) :
    Integrable (𝓕 (fun x => (traceDensity T S G x : ℂ))) := by
  let cs := ComplexStructure.canonical n
  let lam := 1 + (S ^ 2)⁻¹
  have hlam : 0 < lam := by unfold lam; positivity
  have he := funext (correlation_zero cs lam (field T G))
  unfold traceDensity
  rw [← he]
  exact BargmannCorrelation.integrable_fourier_correlation cs hlam
    (integrable_weightedInput (G := fun w j => G w j) (BargmannInput.integrable hg hε))
    hT.le (ae_norm_le_ball T) 0

/-- Plancherel for the literal difference of the two Fourier transforms,
with a quantitative bound in the original spatial scale. -/
theorem bound [NeZero n] (hS : 0 < S) (hT : 0 < T) (hg : Good T ε G)
    (h0 : 0 ≤ ε) (hε : ε ≤ 1) :
    Integrable (fun ξ => ‖𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ -
      𝓕 (fun x => (W S x : ℂ)) ξ‖ ^ 2) ∧
    (∫ ξ, ‖𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ - 𝓕 (fun x => (W S x : ℂ)) ξ‖ ^ 2) ≤
      ((errorBound n T S ε + ε) * S ^ n) ^ 2 := by
  have hc : Continuous (traceDensity T S G) := continuous_density _
    (continuous_lift (ComplexStructure.canonical n) (G := fun w j => G w j)
      (BargmannInput.integrable hg hε))
  have hw : Continuous (W (n := n) S) := by unfold W; fun_prop
  have hb : Integrable (traceDensity T S G) := Chapter20GaussianCorrelation.integrable_density
    (ComplexStructure.canonical n) (by positivity : 0 < 1 + (S ^ 2)⁻¹)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  have hi : Integrable (W (n := n) S) :=
    (GaussianWindowNorms.gaussian (by positivity : 0 < S ^ 2)).1
  obtain ⟨hhat,heq⟩ := parseval_sub
    (f := fun x => (traceDensity T S G x : ℂ)) (g := fun x => (W S x : ℂ))
    ((Complex.continuous_ofReal.comp hc).sub (Complex.continuous_ofReal.comp hw))
    hb.ofReal hi.ofReal (integrable_fourier_density hT hg hε S)
    (integrable_fourier_window n hS)
  refine ⟨hhat,heq.trans_le ?_⟩
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := GaussianWindowNorms.bounds hS (add_nonneg (errorBound_nonneg n T S ε) h0)
    (hc.sub hw).aestronglyMeasurable (pointwise hS hT hg h0 hε)
  exact (Real.sqrt_le_iff.mp h.2.2.2).2

end
end SedenionicHopf.GaussianDensityDifference
