import SedenionicHopf.GaussianWindowNorms
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial mass of an exponentially localized shell

The radial variable has width of order 1/R near the sphere of radius R.
In the coordinate t = R(r − R), a fixed integrable function controls the
shell after factoring out the radial Jacobian at R. The estimate includes
both tails and is uniform under bounded dilations.
-/

namespace SedenionicHopf.DualRadial

open MeasureTheory Metric Set EuclideanWirtinger

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private def majorant (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

private theorem integrable_majorant : Integrable majorant := by
  have hi := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
    (by norm_num [Module.finrank_self])
  convert hi using 1
  funext x
  rw [majorant, Real.rpow_neg (by positivity), Real.rpow_natCast, Real.norm_eq_abs]

private def coeff (d : ℕ) : ℝ := Real.exp 1 * ((d + 2).factorial : ℝ)

private theorem profile (d : ℕ) (t : ℝ) :
    (1 + |t|) ^ d * Real.exp (-|t|) ≤ coeff d * majorant t := by
  have hp := Real.pow_div_factorial_le_exp (1 + |t|) (by positivity) (d + 2)
  have hf : (0 : ℝ) < (d + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [majorant, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mp hp) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel_right, coeff]

/-- The radial Jacobian can be bounded at the scale R while retaining an
integrable envelope in the rescaled distance from the sphere. -/
private theorem pointwise (d : ℕ) {R r : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r) :
    r ^ d * Real.exp (-|R ^ 2 - r ^ 2|) ≤
      R ^ d * coeff d * majorant (R * (r - R)) := by
  have hR0 : 0 < R := by linarith
  have hdist : |R * (r - R)| ≤ |R ^ 2 - r ^ 2| := by
    rw [show R ^ 2 - r ^ 2 = -(r - R) * (R + r) by ring, abs_mul, abs_mul,
      abs_neg, abs_of_pos hR0, abs_of_nonneg (add_nonneg hR0.le hr), mul_comm R]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (abs_nonneg _)
  have hb : r ≤ R * (1 + |R * (r - R)|) := by
    rw [abs_mul, abs_of_pos hR0, mul_add, mul_one]
    have hx := le_mul_of_one_le_left (abs_nonneg (r - R)) hR
    have hy := le_mul_of_one_le_left (mul_nonneg hR0.le (abs_nonneg (r - R))) hR
    linarith [le_abs_self (r - R)]
  calc
    _ ≤ (R * (1 + |R * (r - R)|)) ^ d * Real.exp (-|R * (r - R)|) :=
      mul_le_mul (pow_le_pow_left₀ hr hb d) (Real.exp_le_exp.mpr (neg_le_neg hdist))
        (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc, mul_assoc (R ^ d) (coeff d)]
      exact mul_le_mul_of_nonneg_left (profile d _) (by positivity)

private theorem radial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R →
      (∫ r in Ioi (0 : ℝ), r ^ (k + 1) * Real.exp (-|R ^ 2 - r ^ 2|)) ≤ K * R ^ k := by
  have hC : 0 ≤ coeff (k + 1) := by unfold coeff; positivity
  have hn (t : ℝ) : 0 ≤ majorant t := by unfold majorant; positivity
  refine ⟨coeff (k + 1) * ∫ t, majorant t, mul_nonneg hC (integral_nonneg hn), ?_⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  have hg : Integrable (fun r => R ^ (k + 1) * coeff (k + 1) * majorant (R * (r - R))) :=
    ((integrable_majorant.comp_smul hR0.ne').comp_sub_right R).const_mul _
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), R ^ (k + 1) * coeff (k + 1) * majorant (R * (r - R)) := by
      apply integral_mono_of_nonneg _ hg.integrableOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact pointwise _ hR (mem_Ioi.mp hr).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le
    _ ≤ ∫ r, R ^ (k + 1) * coeff (k + 1) * majorant (R * (r - R)) :=
      setIntegral_le_integral hg (Filter.Eventually.of_forall fun r =>
        mul_nonneg (mul_nonneg (by positivity) hC) (hn _))
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun t => majorant (R * t)) R,
        Measure.integral_comp_mul_left majorant R, abs_of_pos (inv_pos.mpr hR0), smul_eq_mul,
        pow_succ]
      field_simp
      ring

/-- The full shell, including the tails, has mass of order R^(2n−2). -/
theorem mass (n : ℕ) [NeZero n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      Integrable (fun ξ : Source n => Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2|)) ∧
      (∫ ξ : Source n, Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2|)) ≤ C * R ^ (2 * n - 2) := by
  obtain ⟨K, hK, hrad⟩ := radial (2 * n - 2)
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  let V := volume.real (ball (0 : Source n) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨2 ^ (2 * n) * ((2 * n : ℕ) : ℝ) * V * K, by positivity, ?_⟩
  intro R lam hR hl hu
  have hl0 : 0 < lam := by linarith
  let f : Source n → ℝ := fun ξ => Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2|)
  have hi : Integrable f := by
    have hg := GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := Source n) zero_lt_one 0
    have hc : Continuous f := by unfold f; fun_prop
    refine (hg.const_mul (Real.exp (R ^ 2))).mono' hc.aestronglyMeasurable ?_
    filter_upwards with ξ
    unfold f
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    linarith [neg_le_abs (R ^ 2 - ‖ξ‖ ^ 2)]
  have he : (fun ξ : Source n => Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2|)) =
      fun ξ => f (lam⁻¹ • ξ) := by
    funext ξ
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl0).le, inv_mul_eq_div, div_pow]
  rw [he]
  refine ⟨hi.comp_smul (inv_ne_zero hl0.ne'), ?_⟩
  have hn : 0 < n := NeZero.pos n
  have hb : (∫ ξ, f ξ) ≤ ((2 * n : ℕ) : ℝ) * (V * (K * R ^ (2 * n - 2))) := by
    unfold f
    rw [integral_fun_norm_addHaar (volume : Measure (Source n))
      (fun r : ℝ => Real.exp (-|R ^ 2 - r ^ 2|)), hdim, nsmul_eq_mul, smul_eq_mul,
      show 2 * n - 1 = 2 * n - 2 + 1 by omega]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrad hR) hV) (by positivity)
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hl0.le, smul_eq_mul, hdim]
  refine (mul_le_mul (pow_le_pow_left₀ hl0.le hu _) hb ?_ (by positivity)).trans_eq ?_
  · exact integral_nonneg (fun ξ => (Real.exp_pos _).le)
  · ring

end
end SedenionicHopf.DualRadial
