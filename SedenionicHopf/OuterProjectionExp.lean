import SedenionicHopf.OuterProjectionGaussian
import SedenionicHopf.OuterHeight

/-!
# Half-space support of the damping correction in Lemma 20.18

Apply the exponential series to the bounded Gaussian regularizations.
The Lipschitz estimate on the closed right half-plane passes their
corrections to the `L²` limit.
-/

namespace SedenionicHopf.OuterProjectionExp

open MeasureTheory Filter OuterProjectionGaussian OuterProjectionSupport OuterProjectionLimit
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

theorem subtract_one {w : L²} (hr : ∀ᵐ x, 0 ≤ (w x).re) :
    ∃ d : L², ∀ᵐ x, d x = Complex.exp (-2 * w x) - 1 := by
  have hm : MemLp (fun x ↦ Complex.exp (-2 * w x) - 1) 2 volume := by
    refine (Lp.memLp w).of_le_mul (c := 2) ?_ ?_
    · exact (Measurable.sub (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Lp.stronglyMeasurable w).measurable))
        measurable_const).aestronglyMeasurable
    · filter_upwards [hr] with x hx
      simpa only [mul_zero, Complex.exp_zero, sub_zero] using
        OuterHeight.contract hx (w := 0) le_rfl
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

/-- The exponential minus its constant term has nonnegative frequencies. -/
theorem supported_exp {θ : V} {w d : L²} (hs : Supported θ 0 w)
    (hr : ∀ᵐ x, 0 ≤ (w x).re) (he : ∀ᵐ x, d x = Complex.exp (-2 * w x) - 1) :
    Supported θ 0 d := by
  choose u hu using fun n ↦ subtract_one (smooth_nonneg n hr)
  apply supported_limit (u := u)
  · intro n
    obtain ⟨C, hC⟩ := smooth_bounded n w
    apply exp_bounded ((smooth_support hs n).smul (-2)) (C := 2 * C)
    · filter_upwards [Lp.coeFn_smul (-2 : ℂ) (smooth n w), hC] with x hx hc
      rw [hx, Pi.smul_apply, norm_smul, norm_neg, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    · filter_upwards [Lp.coeFn_smul (-2 : ℂ) (smooth n w), hu n] with x hx he'
      rw [hx, Pi.smul_apply, smul_eq_mul, he']
  · have ht := tendsto_iff_norm_sub_tendsto_zero.mp (smooth_limit w)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n ↦ 2 * ‖smooth n w - w‖) ?_ ?_
    · intro n
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (u n) d, Lp.coeFn_sub (smooth n w) w,
        hu n, he, smooth_nonneg n hr, hr] with x h₁ h₂ h₃ h₄ h₅ h₆
      rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄, sub_sub_sub_cancel_right]
      exact OuterHeight.contract h₅ h₆
    · simpa only [mul_zero] using ht.const_mul 2

/-- `D - 1` for the directional holomorphic test is an actual `L²` vector. -/
theorem exists_exp {θ : V} {w : L²} (hs : Supported θ 0 w) (hr : ∀ᵐ x, 0 ≤ (w x).re) :
    ∃ d : L², Supported θ 0 d ∧ ∀ᵐ x, d x = Complex.exp (-2 * w x) - 1 := by
  obtain ⟨d, h⟩ := subtract_one hr
  exact ⟨d, supported_exp hs hr h, h⟩

end SedenionicHopf.OuterProjectionExp
