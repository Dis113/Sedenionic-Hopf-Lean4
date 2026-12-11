import SedenionicHopf.BargmannInput
import SedenionicHopf.Chapter20GaussianCorrelation

/-!
# Joint regularity of the correlation in equation dual33

Passing from the endpoints to displacement and midpoint is a composition
of two measure-preserving shears. The integrable matrix overlap therefore
controls the square of the correlation on the whole product space.
-/

namespace SedenionicHopf.DualCorrelation

open MeasureTheory EuclideanWirtinger BargmannInput GaussianCorrelationConsequences

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

private theorem midpoint {q : Source n → Source n → ℝ}
    (hq : Integrable (fun p : Source n × Source n => q p.1 p.2) (volume.prod volume)) :
    Integrable (fun p : Source n × Source n =>
      q (p.2 + (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)) (volume.prod volume) := by
  have hi : Integrable (fun p : Source n × Source n => q (p.1 + p.2) p.2)
      (volume.prod volume) :=
    ((measurePreserving_add_prod volume volume).integrable_comp hq.aestronglyMeasurable).2 hq
  let c := fun h : Source n => (-1 / 2 : ℝ) • h
  have hc : Measurable c := (continuous_const.smul continuous_id).measurable
  have hs : MeasurePreserving (fun p : Source n × Source n => (p.1, p.2 + c p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (measurable_snd.add (hc.comp measurable_fst))
      (Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume (c x)))
  refine ((hs.integrable_comp hi.aestronglyMeasurable).2 hi).congr ?_
  filter_upwards with p
  change q (p.1 + (p.2 + c p.1)) (p.2 + c p.1) = _
  unfold c
  congr 1 <;> module

private theorem joint (cs : ComplexStructure (Source n)) (lam : ℝ)
    {F : Source n → Fin d → ℂ} (hF : Continuous F) :
    Continuous (Function.uncurry (correlation cs lam F)) := by
  unfold Function.uncurry correlation ProjectiveProjector.hermitianProduct
  apply Continuous.mul
  · fun_prop
  apply continuous_finset_sum
  intro i _
  exact (continuous_star.comp ((continuous_apply i).comp
    (hF.comp (continuous_snd.sub (continuous_const.smul continuous_fst))))).mul
      ((continuous_apply i).comp
        (hF.comp (continuous_snd.add (continuous_const.smul continuous_fst))))

/-- Joint square integrability and continuity for every positive Gaussian parameter. -/
theorem regular {T ε lam : ℝ} {G : Source n → Source d}
    (hl : 0 < lam) (hg : Good T ε G) (hε : ε ≤ 1) :
    let K := correlation (ComplexStructure.canonical n) lam (field T G)
    Integrable (fun p : Source n × Source n => ‖K p.1 p.2‖ ^ 2) (volume.prod volume) ∧
      Continuous (Function.uncurry K) := by
  have hi := BargmannInput.integrable hg hε
  have hF : Continuous (field T G) := BargmannLift.continuous_lift (ComplexStructure.canonical n) hi
  have hb : Integrable (density lam (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl hi
  refine ⟨?_, joint _ _ hF⟩
  simp_rw [correlation_norm_sq]
  exact midpoint (q := traceOverlap lam (field T G)) (integrable_traceOverlap lam hF hb)

end
end SedenionicHopf.DualCorrelation
