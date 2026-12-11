import SedenionicHopf.OuterWindow

/-!
# Cauchy–Schwarz for products with two integrable majorants
-/

namespace SedenionicHopf.OuterCauchy

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {U W Z : X → ℝ}

/-- Includes integrability to make all subsequent comparisons of Bochner
integrals independent of the zero convention for non-integrable inputs. -/
theorem pair (hU : Integrable U μ) (hW : Integrable W μ)
    (pU : ∀ x, 0 ≤ U x) (pW : ∀ x, 0 ≤ W x) :
    Integrable (fun x => Real.sqrt (U x) * Real.sqrt (W x)) μ ∧
    (∫ x, Real.sqrt (U x) * Real.sqrt (W x) ∂μ) ≤
      Real.sqrt (∫ x, U x ∂μ) * Real.sqrt (∫ x, W x ∂μ) := by
  have aux (V : X → ℝ) (hv : Integrable V μ) (pv : ∀ x, 0 ≤ V x) :
      MemLp (fun x => Real.sqrt (V x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable)).mpr
    simpa only [Function.comp_def, Real.sq_sqrt (pv _)] using hv
  have hu := aux U hU pU
  have hw := aux W hW pW
  refine ⟨hu.integrable_mul hw,?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := μ) (f := fun x => Real.sqrt (U x)) (g := fun x => Real.sqrt (W x))
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hu) (by rw [ENNReal.ofReal_ofNat]; exact hw)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow,Real.sq_sqrt (pU _),Real.sq_sqrt (pW _)] using h

theorem compare (hU : Integrable U μ) (hW : Integrable W μ)
    (pU : ∀ x, 0 ≤ U x) (pW : ∀ x, 0 ≤ W x)
    (hz : AEStronglyMeasurable Z μ) (pz : ∀ x, 0 ≤ Z x)
    (hle : ∀ᵐ x ∂μ, Z x ^ 2 ≤ U x * W x) :
    Integrable Z μ ∧ (∫ x, Z x ∂μ) ≤ Real.sqrt (∫ x, U x ∂μ) * Real.sqrt (∫ x, W x ∂μ) := by
  have le : ∀ᵐ x ∂μ, Z x ≤ Real.sqrt (U x) * Real.sqrt (W x) := by
    filter_upwards [hle] with x hx
    rw [← Real.sqrt_mul (pU x)]
    exact (Real.le_sqrt (pz x) (mul_nonneg (pU x) (pW x))).mpr hx
  obtain ⟨hi,ht⟩ := pair hU hW pU pW
  have h := hi.mono' hz (le.mono fun x hx => by rwa [Real.norm_of_nonneg (pz x)])
  exact ⟨h,(integral_mono_ae h hi le).trans ht⟩

end
end SedenionicHopf.OuterCauchy
