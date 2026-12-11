import SedenionicHopf.MeanPairTerm
import SedenionicHopf.MeanGaussianTerm

/-!
# Pointwise lower estimate for the spectral pairing in Theorem 20.13

Completing a square gives a globally nonnegative expression after
adding the pure window error. On the shell the mean cutoff equals one
and the dual multiplier dominates the linear shell weight.
-/

namespace SedenionicHopf.MeanPairPoint

open MeasureTheory Metric EuclideanWirtinger GaussianCorrelationConsequences
  BargmannInput BargmannLinearization GaussianWindowNorms MeanPairTerm
open scoped Real FourierTransform ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T ε S R lam : ℝ} {G : Source n → Source d}

/-- Compact frequency localization ensures absolute convergence of the pairing. -/
theorem integrable (hS : 0 < S) (hR : 1 ≤ R) (hl : 1 + (S ^ 2)⁻¹ ≤ 2)
    (hg : Good T ε G) (hε : ε ≤ 1) : Integrable (integrand T S R G) := by
  let l := 1 + (S ^ 2)⁻¹
  have hp : 0 < l := by unfold l; positivity
  have hlo : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hi : Integrable (traceDensity T S G) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hp
      (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  have hb : Continuous (𝓕 (fun x => (traceDensity T S G x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi.ofReal
  have hw : Integrable (W (n := n) S) :=
    (GaussianWindowNorms.gaussian (by positivity : 0 < S ^ 2)).1
  have hfw : Continuous (𝓕 (fun x : Source n => (W S x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hw.ofReal
  have hm : Continuous (MeanMultiplier.band (n := n)) :=
    Complex.continuous_ofReal.comp (MeanCutoff.smooth n).continuous
  have hs : Continuous (MeanRemainder.spectrum T S R G) :=
    continuous_const.mul ((hm.comp (continuous_const.smul continuous_id)).mul (hb.sub hfw))
  have hd : Continuous (deconvolved l (field T G)) := Continuous.mul (by fun_prop) hb
  have hu := (Complex.continuous_ofReal.comp (DualSymbol.smooth n R l).continuous).mul hd
  have hc : Continuous (integrand T S R G) :=
    Complex.continuous_re.comp (hs.mul (continuous_star.comp hu))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) (3 * R))
  intro ξ hξ
  rw [mem_closedBall_zero_iff, not_le] at hξ
  unfold l at hlo
  simp only [integrand, DualSymbol.cutoff, DualCutoff.supported hR hlo hl hξ.le,
    Complex.ofReal_zero, zero_mul, map_zero, mul_zero, Complex.zero_re]

private theorem algebra {m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (R t : ℝ) (b w : ℂ) :
    R ^ 2 * (m * a * Real.exp (-t)) * ‖(Real.exp t : ℂ) * b‖ ^ 2 ≤
      2 * (((↑(R ^ 2) : ℂ) * ((m : ℂ) * (b - w))) *
        conj ((a : ℂ) * ((Real.exp t : ℂ) * b))).re +
        R ^ 2 * (m * a * Real.exp t * ‖w‖ ^ 2) := by
  have he : R ^ 2 * (m * a * Real.exp (-t)) * ‖(Real.exp t : ℂ) * b‖ ^ 2 =
      R ^ 2 * (m * a * Real.exp t * ‖b‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      Real.exp_neg]
    field_simp
    ring
  rw [he, ← sub_nonneg]
  refine le_of_le_of_eq (mul_nonneg (by positivity : 0 ≤ R ^ 2 * (m * a * Real.exp t))
    (sq_nonneg ‖b - w‖)) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring

theorem point (T S R : ℝ) (G : Source n → Source d) (ξ : Source n) :
    let l := 1 + (S ^ 2)⁻¹
    R ^ 2 * (MeanCutoff.m (R⁻¹ • ξ) * DualSymbol.cutoff R l ξ *
        Real.exp (-(π * ‖ξ‖ ^ 2 / (2 * l)))) * ‖deconvolved l (field T G) ξ‖ ^ 2 ≤
      2 * integrand T S R G ξ + R ^ 2 * MeanGaussianTerm.error S R ξ := by
  intro l
  exact algebra (MeanCutoff.nonneg (R⁻¹ • ξ)) (DualCutoff.nonneg (R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2))
    R (π * ‖ξ‖ ^ 2 / (2 * l)) (𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ)
    (𝓕 (fun x : Source n => (W S x : ℂ)) ξ)

private theorem plateau (hR : 0 < R) (hl : 1 ≤ lam) (hu : lam ≤ 1.1) (ξ : Source n)
    (hx : R ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / lam ^ 2 ∧ ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2) :
    MeanCutoff.m (R⁻¹ • ξ) = 1 := by
  have hp := zero_lt_one.trans_le hl
  have he : ‖R⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, inv_mul_eq_div]
  apply MeanCutoff.plateau
  · rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), he, le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < lam ^ 2)).mp hx.1)
    exact le_trans (by nlinarith [sq_nonneg R] : (0.65 : ℝ)^2 * R^2 ≤ R^2 / 2)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), he, div_le_iff₀ (by positivity)]
    refine ((div_le_iff₀ (by positivity : 0 < lam ^ 2)).mp hx.2).trans ?_
    rw [mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu _) (sq_nonneg _)

/-- Lower estimate on the entire shell, including both boundary spheres. -/
theorem shell (hR : 0 < R) (hl : 1 ≤ lam) (hu : lam ≤ 1.1) (ξ : Source n)
    (hx : R ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / lam ^ 2 ∧ ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2) :
    Real.exp (-(π * lam * R ^ 2 / 2)) * (R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2) ≤
      MeanCutoff.m (R⁻¹ • ξ) * DualSymbol.cutoff R lam ξ *
        Real.exp (-(π * ‖ξ‖ ^ 2 / (2 * lam))) := by
  let u := R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2
  have h0 : 0 ≤ u := sub_nonneg.mpr hx.2
  have hp := zero_lt_one.trans_le hl
  have ht : 1 ≤ π * lam / 2 := by nlinarith [Real.two_le_pi]
  have he : π * lam * R ^ 2 / 2 = (π * lam / 2) * u + π * ‖ξ‖ ^ 2 / (2 * lam) := by
    unfold u
    field_simp
    ring
  rw [plateau hR hl hu ξ hx, one_mul, DualSymbol.cutoff, DualCutoff.eq_nonneg h0,
    mul_assoc (1 + u ^ 2), ← Real.exp_add, mul_comm (Real.exp _)]
  exact mul_le_mul (by change u ≤ 1 + u ^ 2; nlinarith [sq_nonneg (u - 1)])
    (Real.exp_le_exp.mpr (by linarith [le_mul_of_one_le_left h0 ht])) (Real.exp_pos _).le
      (by positivity)

end
end SedenionicHopf.MeanPairPoint
