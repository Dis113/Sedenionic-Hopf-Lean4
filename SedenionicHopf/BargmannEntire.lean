import SedenionicHopf.Chapter20GaussianCorrelation
import SedenionicHopf.Chapter20MeanDeficit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphy of the ball-restricted Bargmann integral

In the canonical complex structure the coherent exponential has a
complex-linear differential in the observation variable. On each
compact cylinder it and its differential are bounded. The input
needs only coordinatewise integrability on the original ball.
-/

namespace SedenionicHopf.BargmannEntire

open MeasureTheory Metric Set Filter EuclideanWirtinger BargmannLift BargmannIntegral
open scoped Topology Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T : ℝ}

theorem hermitian (z w : Source n) :
    (ComplexStructure.canonical n).hermitian z w = ⟪w,z⟫_ℂ := by
  rw [ComplexStructure.hermitian_eq_sum, PiLp.inner_apply]
  simp only [RCLike.inner_apply]

private theorem integrate_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : E → ℂ}
    (hg : Integrable g μ) {K : E → E → ℂ} {D : E → E → E →L[ℂ] ℂ}
    (hc : Continuous (Function.uncurry D))
    (hd : ∀ z w, HasFDerivAt (fun y => K y w) (D z w) z)
    (hi : ∀ z, Integrable (fun w => K z w * g w) μ)
    (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ T) : Differentiable ℂ (fun z => ∫ w, K z w * g w ∂μ) := by
  intro x
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_closedBall (0 : E) T)).exists_bound_of_continuousOn hc.continuousOn
  have hdx : Continuous (D x) := hc.comp (continuous_const.prodMk continuous_id)
  letI : SecondCountableTopologyEither E (E →L[ℂ] ℂ) := ⟨Or.inl inferInstance⟩
  have he := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℂ) (μ := μ) (x₀ := x)
    (F := fun z w => K z w * g w)
    (F' := fun z w => g w • D z w) (bound := fun w => ‖g w‖ * C) zero_lt_one
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (hi x) (hg.aestronglyMeasurable.smul hdx.aestronglyMeasurable)
    (by
      filter_upwards [hμ] with w hw
      intro z hz
      rw [norm_smul (g w) (D z w)]
      exact mul_le_mul_of_nonneg_left (hC (z,w)
        ⟨ball_subset_closedBall hz, by simpa [mem_closedBall] using hw⟩) (norm_nonneg _))
    (hg.norm.mul_const C)
    (Eventually.of_forall fun w z _ => (hd z w).mul_const (g w))
  exact he.differentiableAt

/-- Entire scalar integral with an arbitrary integrable coefficient. -/
theorem differentiable_scalar {g : Source n → ℂ} (hg : Integrable g (ballMeasure T)) :
    Differentiable ℂ (scalar (ComplexStructure.canonical n) (ballMeasure T) g) := by
  let cs := ComplexStructure.canonical n
  let D (z w : Source n) : Source n →L[ℂ] ℂ :=
    coherent cs z w • ((π : ℂ) • innerSL ℂ w)
  have hd (z w : Source n) : HasFDerivAt (fun y => coherent cs y w) (D z w) z := by
    simp only [D, coherent, cs, hermitian]
    exact ((innerSL ℂ w).hasFDerivAt.const_mul (π : ℂ)).cexp
  have hc : Continuous (Function.uncurry D) :=
    (continuous_coherent cs).smul (((innerSL ℂ).continuous.comp continuous_snd).const_smul _)
  exact integrate_kernel (K := coherent cs) (D := D) hg hc hd
    (fun z => integrable_coherent_mul cs hg (ae_norm_le_ball T) z) (ae_norm_le_ball T)

/-- The actual Euclidean-valued extension in the normalization of 20.9. -/
def extension (T : ℝ) (G : Source n → Source d) (x : Source n) : Source d :=
  toEuclidean (lift (ComplexStructure.canonical n) T (fun w j => G w j) x)

theorem entire {G : Source n → Source d}
    (hi : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) :
    Differentiable ℂ (extension T G) := by
  rw [differentiable_piLp]
  intro j
  exact differentiable_scalar (integrable_weightedInput (G := fun w j => G w j) hi j)

end
end SedenionicHopf.BargmannEntire
