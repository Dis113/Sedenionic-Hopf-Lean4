import SedenionicHopf.SlicePartition
import SedenionicHopf.WindowDecay

/-!
# Pure window error in the first shell moment

On the shell the radial deficit is bounded by squared frequency.
The exponential tilt can be paid from the Gaussian by replacing S with
the square root of S²/2. The normalized error is Oₙ(S⁻²).
-/

namespace SedenionicHopf.SliceWindow

open MeasureTheory Filter EuclideanWirtinger GaussianWindowNorms WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {S R l T : ℝ}

private theorem pointwise (hS : 1 ≤ S) (hl : 1 ≤ l) (hT : 0 < T)
    (ht : T ^ 2 = S ^ 2 / 2) (ξ : Source n) (hξ : R ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / l ^ 2) :
    (R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2) * Real.exp (π * ‖ξ‖ ^ 2 / l) *
      ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2 ≤
    (2^n)^2 * (‖ξ‖ ^ 2 * ‖𝓕 (fun x : Source n => (W T x : ℂ)) ξ‖ ^ 2) := by
  have hu : R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ ‖ξ‖ ^ 2 :=
    (show R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2 ≤ ‖ξ‖ ^ 2 / l ^ 2 by linarith only [hξ]).trans
      (div_le_self (sq_nonneg _) (one_le_pow₀ hl))
  have he : π * ‖ξ‖ ^ 2 / l + -(2 * π * S ^ 2) * ‖ξ‖ ^ 2 ≤
      -(2 * π * T ^ 2) * ‖ξ‖ ^ 2 := by
    have hm : π * ‖ξ‖ ^ 2 / l ≤ π * ‖ξ‖ ^ 2 * S ^ 2 :=
      (div_le_self (by positivity) hl).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS))
    rw [ht]
    linarith only [hm]
  rw [GaussianWindowFourier.norm_sq (zero_lt_one.trans_le hS),
    GaussianWindowFourier.norm_sq hT]
  calc
    _ = (R ^ 2 - ‖ξ‖ ^ 2 / l ^ 2) * (((S ^ 2)^n) ^ 2 *
          Real.exp (π * ‖ξ‖ ^ 2 / l + -(2 * π * S ^ 2) * ‖ξ‖ ^ 2)) := by
      rw [Real.exp_add]
      ring
    _ ≤ ‖ξ‖ ^ 2 * (((S ^ 2)^n) ^ 2 * Real.exp (-(2 * π * T ^ 2) * ‖ξ‖ ^ 2)) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg _))
        (by positivity) (sq_nonneg _)
    _ = _ := by
      rw [ht, div_pow, div_pow]
      field_simp

/-- The window error as a fraction of the window volume is bounded
independently of the shell radius. -/
theorem bound (n : ℕ) (R : ℝ) (hS : 1 ≤ S) (hl : 1 ≤ l) :
    SlicePartition.moment R l (fun x : Source n => (W S x : ℂ)) ≤
      (2^n * (n:ℝ) / π) / S^2 * (S^2 / 2)^n := by
  let T := Real.sqrt (S ^ 2 / 2)
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have ht : T ^ 2 = S ^ 2 / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hi,hm⟩ := GaussianWindowFourier.second_moment n hT
  have h : Measurable (fun ξ : Source n => ‖ξ‖ ^ 2 / l ^ 2) := by fun_prop
  let E := {ξ : Source n | R ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / l ^ 2 ∧ ‖ξ‖ ^ 2 / l ^ 2 ≤ R ^ 2}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)
  let g := fun ξ : Source n => ‖ξ‖ ^ 2 * ‖𝓕 (fun x : Source n => (W T x : ℂ)) ξ‖ ^ 2
  have hg : Integrable (fun ξ => (2^n)^2 * g ξ) := hi.const_mul _
  unfold SlicePartition.moment
  calc
    _ ≤ ∫ ξ in E, (2^n)^2 * g ξ := by
      refine integral_mono_of_nonneg ?_ hg.integrableOn ?_
      · filter_upwards [ae_restrict_mem hE] with ξ hξ
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2) (Real.exp_pos _).le) (sq_nonneg _)
      · filter_upwards [ae_restrict_mem hE] with ξ hξ
        exact pointwise hS hl hT ht ξ hξ.1
    _ ≤ ∫ ξ, (2^n)^2 * g ξ :=
      setIntegral_le_integral hg (Filter.Eventually.of_forall fun ξ => by unfold g; positivity)
    _ = _ := by
      unfold g
      rw [integral_const_mul, hm, ht, div_pow, div_pow]
      field_simp
      ring

/-- The error divided by the window volume tends to zero uniformly in R. -/
theorem small (n : ℕ) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      let S := width κ Q
      let l := 1 + (S ^ 2)⁻¹
      SlicePartition.moment R l (fun x : Source n => (W S x : ℂ)) ≤ δ * (S ^ 2 / 2)^n := by
  have ht : Tendsto (width κ) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ
  filter_upwards [width_large hκ, ht.eventually (eventually_ge_atTop ((2^n * (n:ℝ) / π) / δ))]
    with Q hs hq
  intro R _ S l
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  refine (bound n R hs hl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_le_iff₀ (by positivity : 0 < S^2), mul_comm δ]
  exact ((div_le_iff₀ hδ).mp hq).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0)) hδ.le)

end
end SedenionicHopf.SliceWindow
