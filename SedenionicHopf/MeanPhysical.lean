import SedenionicHopf.WindowSymbol
import SedenionicHopf.BargmannInput
import SedenionicHopf.GaussianWindowNorms

/-!
# Scalar physical-space estimates for the first moment in Theorem 20.13

The trace of the mixed Hessian gives the intrinsic normalized energy
deficit up to the exact factor πn. The terminal term in the commutator
uses the full Gaussian mass.
-/

namespace SedenionicHopf.MeanPhysical

open MeasureTheory Metric Filter EuclideanWirtinger WindowSymbol GaussianWindowNorms
  MetricDiscrepancy ControlledHolomorphicGauge BargmannInput UniformProjectiveChart
  ProjectiveHolomorphic ProjectiveMetric HermitianTraceBound
open scoped Real ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {U : Source n → ℝ} {G : Source n → Source d}
  {f : Source n → Projectivization ℂ (Source d)} {T S ε C : ℝ}

/-- The terminal potential estimate requires only the uniform error on the ball. -/
theorem terminal
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G) (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x)
    (hS : 0 < S) (hε : 0 ≤ ε) :
    Integrable (fun x => (↑(U x * potentialError G x) : ℂ)) ∧
      (∫ x, ‖(↑(U x * potentialError G x) : ℂ)‖) ≤ C * (ε * (S ^ 2) ^ n) := by
  obtain ⟨hs,hc⟩ := product_regular hU.1 hU.2.1 hU.2.2 (BargmannInput.smooth hg)
  have hi : Integrable (fun x => (↑(U x * potentialError G x) : ℂ)) :=
    hs.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hw,he⟩ := gaussian (n := n) (sq_pos_of_pos hS)
  refine ⟨hi, ?_⟩
  rw [← he, ← mul_assoc, ← integral_const_mul]
  apply integral_mono hi.norm (hw.const_mul _)
  intro x
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ ball 0 T
  · rw [mul_right_comm C]
    exact mul_le_mul (hm x) (hg.2.2 x hx) (abs_nonneg _) ((abs_nonneg _).trans (hm x))
  · have hu := image_eq_zero_of_nmem_tsupport (fun h => hx (hU.2.2 h))
    rw [hu, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC hε) (Real.exp_pos _).le

variable [NeZero n]

/-- Pointwise scalar trace identity, valid without a contractivity hypothesis. -/
theorem trace_eq (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y) (U : Source n → ℝ) {x : Source n} (hx : x ∈ ball 0 T) :
    (∑ j : Fin n, entry U (potentialError G) j j x) =
      (↑(U x * π * (-(n * projectiveDeficit f x))) : ℂ) := by
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn isOpen_ball hg.1
  have he := form_apply_of_lift isOpen_ball ha hg.2.1 hrep hx
  have hf : HasHolomorphicLiftAt f x := ⟨_,isOpen_ball,hx,G,hg.1,hg.2.1,hrep⟩
  rw [projectiveDeficit, ← traceDeficit_eq_mul_energyDeficit, traceDeficit,
    ← Finset.sum_neg_distrib, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry, he, form_self hf, e, EuclideanSpace.norm_single, norm_one, one_pow, neg_sub,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
  rfl

/-- The absolute deficit controls the trace in every complex dimension. -/
theorem bound_abs
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y)
    (hi : IntegrableOn (fun x => W S x * |projectiveDeficit f x|) (ball 0 T))
    (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x) :
    Integrable (fun x => ∑ j : Fin n, entry U (potentialError G) j j x) ∧
      (∫ x, ‖∑ j : Fin n, entry U (potentialError G) j j x‖) ≤
        C * (π * n * ∫ x in ball (0 : Source n) T, W S x * |projectiveDeficit f x|) := by
  have htr : Integrable (fun x => ∑ j : Fin n, entry U (potentialError G) j j x) := by
    apply integrable_finset_sum
    intro j _
    obtain ⟨hs,hc⟩ := entry_regular hU.1 hU.2.1 hU.2.2 (BargmannInput.smooth hg) j j
    exact hs.continuous.integrable_of_hasCompactSupport hc
  have hz (x : Source n) (hx : x ∉ ball 0 T) :
      ‖∑ j : Fin n, entry U (potentialError G) j j x‖ = 0 := by
    have hu := image_eq_zero_of_nmem_tsupport (fun h => hx (hU.2.2 h))
    simp [entry, hu]
  refine ⟨htr, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_mono_on htr.norm.integrableOn (hi.const_mul _) measurableSet_ball
  intro x hx
  rw [trace_eq hg hrep U hx, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos Real.pi_pos, abs_neg, abs_mul, Nat.abs_cast]
  have hw : 0 ≤ C * W S x := mul_nonneg hC (Real.exp_pos _).le
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hm x) Real.pi_pos.le)
    (le_refl (n * |projectiveDeficit f x|)) (by positivity)
    (mul_nonneg hw Real.pi_pos.le)).trans_eq (by ring)

/-- For a contractive map the absolute value on the deficit is unnecessary. -/
theorem bound
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y)
    (hf : ∀ x ∈ ball (0 : Source n) T, HasContractiveMetricAt f x)
    (hi : IntegrableOn (fun x => W S x * projectiveDeficit f x) (ball 0 T))
    (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x) :
    Integrable (fun x => ∑ j : Fin n, entry U (potentialError G) j j x) ∧
      (∫ x, ‖∑ j : Fin n, entry U (potentialError G) j j x‖) ≤
        C * (π * n * ∫ x in ball (0 : Source n) T, W S x * projectiveDeficit f x) := by
  have he : (fun x => W S x * projectiveDeficit f x) =ᵐ[volume.restrict (ball 0 T)]
      (fun x => W S x * |projectiveDeficit f x|) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [abs_of_nonneg (projectiveDeficit_nonneg (hf x hx))]
  rw [integral_congr_ae he]
  exact bound_abs hU hg hrep (hi.congr_fun_ae he) hC hm

end
end SedenionicHopf.MeanPhysical
