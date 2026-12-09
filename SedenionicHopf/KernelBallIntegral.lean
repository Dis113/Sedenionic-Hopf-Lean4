import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Difference kernels on Euclidean balls

The scalar term in the Fourier transfer argument is a double integral over
an actual Euclidean ball.  This module identifies it with the integral of
the kernel against the volume of the intersection of two translated balls.
The proof uses the measure-preserving change of variables
`(x, y) ↦ (x - y, y)` and Fubini.  Integrability is established independently
on both sides, including after a positive spatial dilation.
-/

namespace SedenionicHopf.KernelBallIntegral

open MeasureTheory Metric Set

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def shiftedKernel (a : V → ℝ) (T : ℝ) (p : V × V) : ℝ :=
  {p : V × V | p.1 + p.2 ∈ ball (0 : V) T}.indicator
    (fun p => a p.1 * (ball (0 : V) T).indicator (fun _ => 1) p.2) p

private theorem shiftedKernel_integrable {a : V → ℝ} (ha : Integrable a)
    (T : ℝ) : Integrable (shiftedKernel a T) (volume.prod volume) := by
  have hBall : Integrable ((ball (0 : V) T).indicator (fun _ => (1 : ℝ))) := by
    apply (integrable_indicator_iff measurableSet_ball).2
    exact integrableOn_const.2 (Or.inr measure_ball_lt_top)
  exact (ha.mul_prod hBall).indicator
    (measurableSet_ball.preimage (measurable_fst.add measurable_snd))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem shiftedKernel_sub (a : V → ℝ) (T : ℝ) (p : V × V) :
    shiftedKernel a T (p.1 - p.2, p.2) =
      (ball (0 : V) T ×ˢ ball (0 : V) T).indicator
        (fun p => a (p.1 - p.2)) p := by
  classical
  simp only [shiftedKernel, Set.indicator, mem_setOf_eq, Prod.fst, Prod.snd,
    sub_add_cancel, mem_prod]
  split_ifs <;> simp_all

private theorem integral_shiftedKernel (a : V → ℝ) (T : ℝ) (v : V) :
    (∫ y, shiftedKernel a T (v, y)) =
      a v * volume.real (ball (0 : V) T ∩ ball (-v) T) := by
  have hset : MeasurableSet (ball (0 : V) T ∩ ball (-v) T) :=
    measurableSet_ball.inter measurableSet_ball
  calc
    (∫ y, shiftedKernel a T (v, y)) =
        ∫ y, (ball (0 : V) T ∩ ball (-v) T).indicator (fun _ => a v) y := by
      apply integral_congr_ae
      filter_upwards with y
      have he : v + y ∈ ball (0 : V) T ↔ y ∈ ball (-v) T := by
        simp only [mem_ball, dist_eq_norm, sub_zero, sub_neg_eq_add, add_comm]
      by_cases hy : y ∈ ball (0 : V) T <;>
        by_cases hv : y ∈ ball (-v) T <;>
          simp_all [shiftedKernel, Set.indicator, mem_ball] <;>
            split_ifs <;> simp_all <;> linarith
    _ = _ := by
      rw [integral_indicator_const _ hset, smul_eq_mul, mul_comm]

/-- An `L¹` difference kernel is integrable on the product of two finite
Euclidean balls.  No boundedness of the kernel is assumed. -/
theorem kernel_integrable {a : V → ℝ} (ha : Integrable a) (T : ℝ) :
    Integrable (fun p : V × V => a (p.1 - p.2))
      ((volume.restrict (ball (0 : V) T)).prod
        (volume.restrict (ball (0 : V) T))) := by
  have hF := shiftedKernel_integrable ha T
  have hG := ((measurePreserving_sub_prod (volume : Measure V) volume).integrable_comp
    hF.aestronglyMeasurable).2 hF
  rw [Measure.prod_restrict]
  apply (integrable_indicator_iff (measurableSet_ball.prod measurableSet_ball)).1
  simpa only [Function.comp_def, shiftedKernel_sub] using hG

/-- The literal overlap-weighted kernel is integrable on the full space. -/
theorem weighted_overlap_integrable {a : V → ℝ} (ha : Integrable a) (T : ℝ) :
    Integrable (fun v => a v * volume.real (ball (0 : V) T ∩ ball (-v) T)) := by
  simpa only [integral_shiftedKernel] using
    (shiftedKernel_integrable ha T).integral_prod_left

/-- Fubini and translation invariance turn the double difference-kernel
integral into the actual volume of the intersection of translated balls. -/
theorem integral_kernel_eq_overlap {a : V → ℝ} (ha : Integrable a) (T : ℝ) :
    (∫ p : V × V, a (p.1 - p.2)
      ∂((volume.restrict (ball (0 : V) T)).prod
        (volume.restrict (ball (0 : V) T)))) =
      ∫ v, a v * volume.real (ball (0 : V) T ∩ ball (-v) T) := by
  have hF := shiftedKernel_integrable ha T
  have hPres := measurePreserving_sub_prod (volume : Measure V) volume
  have hMap : AEStronglyMeasurable (shiftedKernel a T)
      (Measure.map (fun p : V × V => (p.1 - p.2, p.2)) (volume.prod volume)) := by
    rw [hPres.map_eq]
    exact hF.aestronglyMeasurable
  have hChange := integral_map hPres.measurable.aemeasurable hMap
  rw [hPres.map_eq] at hChange
  rw [Measure.prod_restrict, ← integral_indicator
    (measurableSet_ball.prod measurableSet_ball)]
  calc
    (∫ p : V × V, (ball (0 : V) T ×ˢ ball (0 : V) T).indicator
        (fun p => a (p.1 - p.2)) p ∂volume.prod volume) =
        ∫ p : V × V, shiftedKernel a T (p.1 - p.2, p.2) ∂volume.prod volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => (shiftedKernel_sub a T p).symm)
    _ = ∫ p : V × V, shiftedKernel a T p ∂volume.prod volume := hChange.symm
    _ = ∫ v, ∫ y, shiftedKernel a T (v, y) := integral_prod _ hF
    _ = _ := by simp only [integral_shiftedKernel]

/-- Integrability of the spatially dilated difference kernel. -/
theorem scaled_kernel_integrable {a : V → ℝ} (ha : Integrable a)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    Integrable (fun p : V × V => a (R⁻¹ • (p.1 - p.2)))
      ((volume.restrict (ball (0 : V) T)).prod
        (volume.restrict (ball (0 : V) T))) :=
  kernel_integrable (ha.comp_smul (inv_ne_zero hR.ne')) T

/-- Integrability of the overlap-weighted kernel at a positive spatial
scale, with the overlap still expressed by the actual ball intersection. -/
theorem scaled_weighted_overlap_integrable {a : V → ℝ} (ha : Integrable a)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    Integrable (fun v => a v * volume.real (ball (0 : V) T ∩ ball (-(R • v)) T)) := by
  have h := (weighted_overlap_integrable (ha.comp_smul (inv_ne_zero hR.ne')) T).comp_smul hR.ne'
  simpa only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] using h

/-- The scalar integral in the transfer argument, including its genuine
Euclidean Jacobian `R ^ finrank ℝ V`. -/
theorem integral_scaled_kernel_eq_overlap {a : V → ℝ} (ha : Integrable a)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    (∫ p : V × V, a (R⁻¹ • (p.1 - p.2))
      ∂((volume.restrict (ball (0 : V) T)).prod
        (volume.restrict (ball (0 : V) T)))) =
      R ^ Module.finrank ℝ V *
        ∫ v, a v * volume.real (ball (0 : V) T ∩ ball (-(R • v)) T) := by
  rw [integral_kernel_eq_overlap (ha.comp_smul (inv_ne_zero hR.ne')) T]
  simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun v => a v * volume.real (ball (0 : V) T ∩ ball (-(R • v)) T)) hR.le

end

end SedenionicHopf.KernelBallIntegral
