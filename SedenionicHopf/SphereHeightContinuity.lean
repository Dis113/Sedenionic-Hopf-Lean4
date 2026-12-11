import SedenionicHopf.SphereLog
import SedenionicHopf.OuterProjectionLimit

/-!
# Continuity of the clipped input in the center

For every finite exponent the translated height is bounded by the
normalized input. Along a convergent sequence of centers, only countably
many representatives need to be compared on a common conull set.
-/

namespace SedenionicHopf.SphereHeightContinuity

open MeasureTheory Filter EuclideanWirtinger SphereWindow SphereHeight SphereLog
open scoped Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n D : ℕ} {R A : ℝ}

private theorem bound (hR : 0 < R) (hA : 0 < A) (f : Source n → ℂ)
    (y x : Source n) : ‖(H D R A f (y,x) : ℂ)‖ ≤ ‖f x‖ / A := by
  have hu := div_nonneg (norm_nonneg (f x)) hA.le
  have hb : 1 ≤ bracket R y x ^ D := one_le_pow₀ (one hR y x)
  rw [Complex.norm_real, Real.norm_eq_abs, H, abs_of_nonneg (nonneg _ _ _), height]
  refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (le_max_left _ _))).trans ?_
  rw [sub_le_iff_le_add]
  exact max_le (le_add_of_nonneg_left hu)
    ((div_le_self hu hb).trans (le_add_of_nonneg_right zero_le_one))

private theorem center (hR : 0 < R) (f : Source n → ℂ) (x : Source n) :
    Continuous (fun y => (H D R A f (y,x) : ℂ)) := by
  have hb : Continuous (fun y => bracket R y x) := by unfold bracket; fun_prop
  have hv : Continuous (fun y => (‖f x‖ / A) / bracket R y x ^ D) :=
    continuous_const.div (hb.pow D) (fun y =>
      (pow_pos (zero_lt_one.trans_le (one hR y x)) D).ne')
  exact Complex.continuous_ofReal.comp ((continuous_const.max hv).log
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))

/-- The L²-valued height depends continuously on y, independently of
the representatives selected in the individual slices. -/
theorem continuous_height {f : Lp ℂ 2 (volume : Measure (Source n))}
    {F : Source n → Lp ℂ 2 (volume : Measure (Source n))}
    (hR : 0 < R) (hA : 0 < A) (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ)) :
    Continuous F := by
  apply continuous_iff_seqContinuous.mpr
  intro u y hu
  apply OuterProjectionLimit.dominated ((Lp.memLp f).norm.const_mul (2 / A))
  · intro i
    filter_upwards [hF (u i), hF y] with x hi hy
    rw [Function.comp_apply, hi, hy]
    exact (norm_sub_le _ _).trans ((add_le_add (bound hR hA f (u i) x)
      (bound hR hA f y x)).trans_eq (by ring))
  · filter_upwards [ae_all_iff.mpr (fun i => hF (u i)), hF y] with x hi hy
    simp only [Function.comp_apply, hi, hy]
    exact ((center hR f x).tendsto y).comp hu

end
end SedenionicHopf.SphereHeightContinuity
