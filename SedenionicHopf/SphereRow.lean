import SedenionicHopf.SpherePair
import SedenionicHopf.SphereWeighted
import SedenionicHopf.SphereBudget

/-!
# Summing the directional correction costs in Theorem 20.19

For a fixed window center, the nonnegative weighted logarithmic integral
of the sum of tube averages controls each individual integral. This gives
integrability before the directional estimates are applied and summed.
-/

namespace SedenionicHopf.SphereRow

open MeasureTheory Filter EuclideanWirtinger Finset SphereWindow SphereWeighted
open OuterBudget (Bound)
open OuterProjection (project)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n D : ℕ} {ι : Type} {s : Finset ι} {R A C T : ℝ}
  {θ : ι → Source n} {a : ι → Lp ℂ 2 (volume : Measure (Source n))}
  {f F : Lp ℂ 2 (volume : Measure (Source n))} {χ : Source n → ℝ} {y : Source n}

/-- The same constant works for all directions together at this center. -/
theorem sum_bound (hR : 1 ≤ R) (hC : 0 ≤ C)
    (htotal : Bound volume (fun x => weighted_log (Tube.order n) D R A f
      (fun z => ∑ i ∈ s, TubeStability.average R (a i) (θ i) z) (y,x)) T)
    (hsingle : ∀ i ∈ s, Integrable (fun x => weighted_log (Tube.order n) D R A f
      (TubeStability.average R (a i) (θ i)) (y,x)) →
      Bound volume (fun x => χ (scaled R y x)^2 * ‖a i x‖^2 * ‖project (θ i) F x‖^2)
        (C * ∫ x, weighted_log (Tube.order n) D R A f
          (TubeStability.average R (a i) (θ i)) (y,x))) :
    Bound volume (SpherePair.costEnergy s (fun x => χ (scaled R y x)) a
      (fun i => project (θ i) F)) (C * T) := by
  let W (i : ι) (x : Source n) := weighted_log (Tube.order n) D R A f
    (TubeStability.average R (a i) (θ i)) (y,x)
  have ht : Bound volume (fun x => ∑ i ∈ s, W i x) T := by
    convert htotal using 1
    funext x
    simp only [W, weighted_log, Finset.mul_sum, Finset.sum_mul]
  have hn (i : ι) (x : Source n) : 0 ≤ W i x :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one
      (zero_lt_one.trans_le hR) y x)) _) (TubeStability.nonneg hR _ _ _)) (sq_nonneg _)
  have hi (i : ι) (hi : i ∈ s) : Integrable (W i) := by
    have hb : Measurable (bracket R y) := by unfold bracket; fun_prop
    have hm := (SphereLog.measurable D R A (Lp.stronglyMeasurable f).measurable).comp
      (measurable_const (a := y) |>.prodMk measurable_id)
    have hw : Measurable (W i) := ((hb.pow_const (Tube.order n)).mul
      (TubeStability.measurable hR (a i) (θ i))).mul (hm.pow_const (2 : ℕ))
    refine ht.1.mono' hw.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hn i x)]
    exact single_le_sum (fun j _ => hn j x) hi
  have hs := SphereBudget.sum_bound s (fun i h => hsingle i h (hi i h))
  refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
  rw [← Finset.mul_sum, ← integral_finset_sum s hi]
  exact mul_le_mul_of_nonneg_left ht.2.2 hC

end
end SedenionicHopf.SphereRow
