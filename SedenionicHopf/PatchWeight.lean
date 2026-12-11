import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Polynomial weights for averaging over patches

The weight varies by at most a fixed factor over a ball of radius R.
When the exponent exceeds the real dimension, its total mass is a
constant multiple of the volume of that ball, uniformly in the centre.
-/

namespace SedenionicHopf.PatchWeight

open MeasureTheory Metric

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def weight (m : ℕ) (R : ℝ) (z x : E) : ℝ := ((1 + ‖x - z‖ / R) ^ m)⁻¹

theorem le_one (m : ℕ) {R : ℝ} (hR : 0 < R) (z x : E) : weight m R z x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR.le)))

theorem nonneg (m : ℕ) {R : ℝ} (hR : 0 < R) (z x : E) : 0 ≤ weight m R z x := by
  unfold weight
  positivity

theorem continuous_weight (m : ℕ) {R : ℝ} (hR : 0 < R) (z : E) :
    Continuous (weight m R z) := by
  unfold weight
  apply Continuous.inv₀
  · fun_prop
  · intro x
    positivity

theorem compare (m : ℕ) {R : ℝ} (hR : 0 < R) (z : E) {x y : E} (h : y ∈ ball x R) :
    weight m R z x ≤ 2 ^ m * weight m R z y := by
  have ht : ‖y - z‖ ≤ R + ‖x - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (dist_triangle y x z).trans (add_le_add (mem_ball.mp h).le le_rfl)
  have hd := div_le_div_of_nonneg_right ht hR.le
  rw [add_div, div_self hR.ne'] at hd
  unfold weight
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [div_nonneg (norm_nonneg (x - z)) hR.le]) m

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact mass relative to a ball for any normalization of Haar measure. -/
theorem mass (μ : Measure E) [Measure.IsAddHaarMeasure μ] {m : ℕ}
    (hm : Module.finrank ℝ E < m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {R : ℝ}, 0 < R → ∀ z : E, Integrable (weight m R z) μ ∧
      (∫ x, weight m R z x ∂μ) = L * μ.real (ball (0 : E) R) := by
  let f : E → ℝ := fun x => ((1 + ‖x‖) ^ m)⁻¹
  have hf : Integrable f μ := by
    have hi := integrable_one_add_norm (μ := μ) (r := (m : ℝ)) (by exact_mod_cast hm)
    convert hi using 1
    funext x
    unfold f
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hv : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨(∫ x, f x ∂μ) / μ.real (ball (0 : E) 1),
    div_nonneg (integral_nonneg (fun x => by unfold f; positivity)) hv.le, ?_⟩
  intro R hR z
  have hw : weight m R z = fun x => f (R⁻¹ • (x - z)) := by
    funext x
    unfold weight f
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_eq_div]
  rw [hw]
  refine ⟨(hf.comp_smul (inv_ne_zero hR.ne')).comp_sub_right z, ?_⟩
  have hball : μ.real (ball (0 : E) R) =
      R ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos μ (0 : E) hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rw [integral_sub_right_eq_self (μ := μ) (fun x => f (R⁻¹ • x)) z,
    Measure.integral_comp_inv_smul_of_nonneg μ f hR.le, smul_eq_mul, hball,
    mul_left_comm, div_mul_cancel₀ _ hv.ne']

end
end SedenionicHopf.PatchWeight
