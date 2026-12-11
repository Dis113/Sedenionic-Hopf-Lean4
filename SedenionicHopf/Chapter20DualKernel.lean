import SedenionicHopf.DualSymbol
import SedenionicHopf.DualPlancherel

/-!
# The complementary weighted integral in the proof of equation dual33

The bound includes the full polynomial weight, integrability on each
slice and integrability of the resulting function of the displacement.
-/

namespace SedenionicHopf.Chapter20DualKernel

open MeasureTheory Metric Filter EuclideanWirtinger DualSymbol DualEnvelope
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n m k : ℕ} {R lam : ℝ}

/-- L_h, the inverse transform of the localized and shifted Gaussian. -/
def kernel (R lam : ℝ) (h : Source n) : Source n → ℂ :=
  𝓕⁻ (fun ξ => (symbol R lam h ξ : ℂ))

def energy (m : ℕ) (R lam : ℝ) (h y : Source n) : ℝ :=
  ‖kernel R lam h y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)

theorem measurable (n m : ℕ) (R lam : ℝ) :
    StronglyMeasurable (fun h : Source n => ∫ y, energy m R lam h y) := by
  have hk : StronglyMeasurable (Function.uncurry (kernel (n := n) R lam)) := by
    change StronglyMeasurable (fun p : Source n × Source n =>
      𝓕⁻ (fun ξ => (symbol R lam p.1 ξ : ℂ)) p.2)
    simp_rw [Real.fourierIntegralInv_eq']
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    have ha := (smooth n R lam).continuous
    have hj := (ComplexStructure.canonical n).J.continuous
    unfold Function.uncurry symbol DualGaussian.G DualGaussian.base
    fun_prop
  apply StronglyMeasurable.integral_prod_right
  refine (hk.norm.pow 2).mul ?_
  exact (show Continuous (fun p : Source n × Source n =>
    (1 + (‖p.2‖ + ‖p.1‖) / R) ^ (2*m)) by fun_prop).stronglyMeasurable

theorem slices (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ h : Source n, Integrable (envelope R lam h) →
        Integrable (energy m R lam h) ∧
        (∫ y, energy m R lam h y) ≤ C * ∫ ξ, envelope R lam h ξ := by
  obtain ⟨A,hA,ha⟩ := DualPlancherel.moment n m
  obtain ⟨D,hD,hd⟩ := derivatives n m
  refine ⟨A * D, mul_nonneg hA hD, ?_⟩
  intro R lam hr hl hu h hi
  obtain ⟨hs,hc⟩ := regular hr hl hu h
  let f := fun y : Source n =>
    ‖𝓕 (fun ξ => (symbol R lam h ξ : ℂ)) y‖ ^ 2 * (1 + (‖y‖ + ‖h‖) / R) ^ (2*m)
  obtain ⟨hf,hb⟩ := ha hr (norm_nonneg h) _ hs hc
    (fun ξ => D * envelope R lam h ξ) (hi.const_mul D)
    (fun ξ => mul_nonneg hD (DualEnvelope.nonneg _ _ _ _)) (hd hr hl hu h)
  have he : energy m R lam h = (fun y => f (0 - y)) := by
    funext y
    simp only [energy, kernel, Real.fourierIntegralInv_eq_fourierIntegral_neg, f,
      zero_sub, norm_neg]
  rw [he]
  refine ⟨hf.comp_sub_left 0, ?_⟩
  rw [integral_sub_left_eq_self f volume 0, mul_assoc, ← integral_const_mul]
  exact hb

/-- The second weighted L² bound, for all natural exponents and R ≥ 1. -/
theorem weighted (n m : ℕ) [NeZero n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      (∀ h : Source n, Integrable (energy m R lam h)) ∧
      Integrable (fun h : Source n => ∫ y, energy m R lam h y) ∧
      (∫ h : Source n, ∫ y, energy m R lam h y) ≤ C * R ^ (2*n-2) := by
  obtain ⟨D,hD,hd⟩ := slices n m
  obtain ⟨A,hA,ha⟩ := DualEnvelope.mass n
  refine ⟨D * A, mul_nonneg hD hA, ?_⟩
  intro R lam hr hl hu
  obtain ⟨hi,ht,hb⟩ := ha hr hl hu
  have hs (h : Source n) := hd hr hl hu h (hi h)
  have hr' : 0 < R := by linarith
  have he : Integrable (fun h : Source n => ∫ y, energy m R lam h y) := by
    refine (ht.const_mul D).mono' (measurable n m R lam).aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_of_nonneg (integral_nonneg (fun y => show 0 ≤ energy m R lam h y by
      unfold energy; positivity))]
    exact (hs h).2
  refine ⟨fun h => (hs h).1, he, ?_⟩
  refine (integral_mono he (ht.const_mul D) (fun h => (hs h).2)).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hD

end
end SedenionicHopf.Chapter20DualKernel
