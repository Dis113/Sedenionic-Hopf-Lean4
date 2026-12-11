import SedenionicHopf.SliceCutoff
import SedenionicHopf.PatchCover

/-!
# From localized weighted energy to one enlarged annulus

The annulus is contained in the frequency ball of radius 2R. Passing
from the radial exponential to the annulus weight costs a fixed factor
for its inner edge. The cutoff error is integrated over the same ball.
-/

namespace SedenionicHopf.SliceCapBand

open MeasureTheory Metric Filter EuclideanWirtinger Chapter20Restriction
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private SliceCutoff.interior from SedenionicHopf.SliceCutoff

variable {n : ℕ} {R l j K A V : ℝ} {ξ : Source n}

private theorem shift (hl : 1 ≤ l) (hu : l ≤ 1.01) (hξ : ξ ∈ enlarged R l j) :
    1 ≤ Real.exp (-π*l*(R^2-j)) * (Real.exp (22*π) * Real.exp (π*‖ξ‖^2/l)) := by
  have hp := zero_lt_one.trans_le hl
  have he : l * (‖ξ‖^2 / l^2) = ‖ξ‖^2 / l := by field_simp; ring
  have hx : l*(R^2-j) ≤ 22 + ‖ξ‖^2 / l := by
    linarith only [he,hu,mul_le_mul_of_nonneg_left hξ.2 hp.le]
  rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]

private theorem point (hl : 1 ≤ l) (hu : l ≤ 1.01) (hξ : ξ ∈ enlarged R l j)
    {f g : ℂ} (he : ‖f - (↑(R^2) : ℂ) * g‖^2 ≤ K * R^4 * Real.exp (-π*l*(R^2-j))) :
    ‖f‖^2 ≤ 2 * R^4 * Real.exp (-π*l*(R^2-j)) *
      (K + Real.exp (22*π) * (‖g‖^2 * Real.exp (π*‖ξ‖^2/l))) := by
  let z := (↑(R^2) : ℂ) * g
  have hf : ‖f‖ ≤ ‖f - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f-z) z
  have hz : ‖z‖^2 = R^4 * ‖g‖^2 := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    ring
  refine ((pow_le_pow_left₀ (norm_nonneg _) hf 2).trans add_sq_le).trans ?_
  rw [hz]
  refine (mul_le_mul_of_nonneg_left (add_le_add he
    (le_mul_of_one_le_right (by positivity : 0 ≤ R^4 * ‖g‖^2) (shift hl hu hξ)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The two energy estimates have the same order after integration. -/
theorem bound [NeZero n] (hr : 0 < R) (hR : 40000 ≤ R^2) (hl : 1 ≤ l) (hu : l ≤ 1.01)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hK : 0 ≤ K)
    (hv : volume.real (ball (0 : Source n) (2*R)) ≤ V * R^(2*n))
    {f g : Source n → ℂ} (hg : Continuous g)
    (ha : (∫ ξ in closedBall (0 : Source n) (2*R), ‖g ξ‖^2 * Real.exp (π*‖ξ‖^2/l))
      ≤ A * R^(2*n))
    (he : ∀ ξ ∈ enlarged R l j, ‖f ξ - (↑(R^2) : ℂ) * g ξ‖^2 ≤
      K * R^4 * Real.exp (-π*l*(R^2-j))) :
    (∫ ξ in enlarged R l j, ‖f ξ‖^2) ≤
      2 * (V * K + Real.exp (22*π) * A) * R^(2*n+4) * Real.exp (-π*l*(R^2-j)) := by
  let D := closedBall (0 : Source n) (2*R)
  let w := fun ξ : Source n => ‖g ξ‖^2 * Real.exp (π*‖ξ‖^2/l)
  let M := 2 * R^4 * Real.exp (-π*l*(R^2-j))
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : enlarged R l j ⊆ D := fun _ hξ => mem_closedBall_zero_iff.mpr
    ((SliceCutoff.interior hR hl hu hj hj' hξ hr).2.trans (by linarith))
  have hi : IntegrableOn w D :=
    (show Continuous w by unfold w; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hc : IntegrableOn (fun _ => K) D :=
    integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)
  have hg' : IntegrableOn (fun ξ => M * (K + Real.exp (22*π) * w ξ)) D :=
    (hc.add (hi.const_mul (Real.exp (22*π)))).const_mul M
  calc
    _ ≤ ∫ ξ in enlarged R l j, M * (K + Real.exp (22*π) * w ξ) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hg'.mono_set hs) ?_
      filter_upwards [ae_restrict_mem (measurableSet_enlarged R l j)] with ξ hξ
      exact point hl hu hξ (he ξ hξ)
    _ ≤ ∫ ξ in D, M * (K + Real.exp (22*π) * w ξ) := by
      refine setIntegral_mono_set hg' ?_ (Eventually.of_forall fun ξ => @hs ξ)
      filter_upwards with ξ
      exact mul_nonneg hm (add_nonneg hK (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)))
    _ ≤ M * ((V * R^(2*n)) * K + Real.exp (22*π) * (A * R^(2*n))) := by
      rw [integral_const_mul, integral_add hc (hi.const_mul _), setIntegral_const,
        smul_eq_mul, integral_const_mul]
      have hv' : volume.real D ≤ V * R^(2*n) := by
        unfold D
        rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
        exact hv
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hv' hK)
        (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)) hm
    _ = _ := by unfold M; rw [pow_add]; ring

end
end SedenionicHopf.SliceCapBand
