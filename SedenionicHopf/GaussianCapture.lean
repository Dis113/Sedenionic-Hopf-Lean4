import SedenionicHopf.BargmannInput
import SedenionicHopf.BallAverages

/-!
# A uniform lower bound for the truncated displacement integral

On the frequency ball of radius 2R, the ball of radius 5R in the
displacement variable contains a full unit ball about the Gaussian
center. This applies to both the original and the localized spectra.
-/

namespace SedenionicHopf.GaussianCapture

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  BallAverages
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l : ℝ}

/-- Mass recovered from each shifted Gaussian, uniformly in the frequency. -/
def mass (n : ℕ) : ℝ :=
  Real.exp (-(2*π)) * volume.real (ball (0 : Source n) 1)

theorem mass_pos (n : ℕ) : 0 < mass n :=
  mul_pos (Real.exp_pos _) (volume_real_ball_pos _ zero_lt_one)

private def kernel (l : ℝ) (ξ h : Source n) : ℝ :=
  Real.exp (-π*l*‖h + (1/l) • (ComplexStructure.canonical n).J ξ‖^2)

private theorem lower (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    (ξ : Source n) (hξ : ξ ∈ closedBall (0 : Source n) (2*R)) :
    mass n ≤ ∫ h in ball (0 : Source n) (5*R), kernel l ξ h := by
  let a := (1/l) • (ComplexStructure.canonical n).J ξ
  have hp := zero_lt_one.trans_le hl
  have ha : ‖a‖ ≤ 2*R := by
    rw [mem_closedBall_zero_iff] at hξ
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ComplexStructure.norm_J]
    exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one hp |>.mpr hl)).trans hξ
  have hh : ball (-a) 1 ⊆ ball (0 : Source n) (5*R) := by
    intro x hx
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
    rw [mem_ball_zero_iff]
    linarith only [norm_sub_le (x+a) a, show ‖x+a-a‖ = ‖x‖ by rw [add_sub_cancel_right],
      hx, ha, hR]
  have hc : Continuous (kernel l ξ) := by unfold kernel; fun_prop
  have hi (z : Source n) (r : ℝ) : IntegrableOn (kernel l ξ) (ball z r) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  refine le_trans ?_ (setIntegral_mono_set (hi _ _)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall hh))
  unfold mass
  rw [← Measure.addHaar_real_ball_center volume (-a) 1]
  refine setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne ?_ (hi _ _)
  intro h hmem
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hmem
  apply Real.exp_le_exp.mpr
  have hle := mul_le_mul hu (pow_le_one₀ (norm_nonneg (h+a)) hmem.le (n := 2))
    (sq_nonneg _) (by norm_num)
  change -(2*π) ≤ -π*l*‖h+a‖^2
  linarith only [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]

/-- Recover the energy on a closed frequency ball by integrating the
shifted estimates on a bounded open displacement ball. -/
theorem bound (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    {f g : Source n → ℝ} (hf : Continuous f) (hn : ∀ ξ, 0 ≤ f ξ)
    (hg : IntegrableOn g (ball 0 (5*R)))
    (h : ∀ᵐ h ∂volume.restrict (ball (0 : Source n) (5*R)),
      (∫ ξ in closedBall (0 : Source n) (2*R),
        f ξ * Real.exp (-π*l*‖h + (1/l) • (ComplexStructure.canonical n).J ξ‖^2)) ≤ g h) :
    mass n * (∫ ξ in closedBall (0 : Source n) (2*R), f ξ) ≤ ∫ h in ball 0 (5*R), g h := by
  let B := closedBall (0 : Source n) (2*R)
  let A := ball (0 : Source n) (5*R)
  let F := fun p : Source n × Source n => f p.1 * kernel l p.1 p.2
  have hc : Continuous F := by
    refine (hf.comp continuous_fst).mul ?_
    unfold kernel
    have hJ := (ComplexStructure.canonical n).J.continuous
    fun_prop
  have hi : Integrable F ((volume.restrict B).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall 0 (2*R)).prod (isCompact_closedBall 0 (5*R)))).mono_set
      (Set.prod_mono Set.Subset.rfl ball_subset_closedBall)
  calc
    _ ≤ ∫ ξ in B, ∫ h in A, F (ξ,h) := by
      rw [mul_comm, ← integral_mul_const]
      refine setIntegral_mono_on ((hf.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2*R))).mul_const _) hi.integral_prod_left
        measurableSet_closedBall ?_
      intro ξ hξ
      dsimp only [F]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (lower hR hl hu ξ hξ) (hn ξ)
    _ = ∫ h in A, ∫ ξ in B, F (ξ,h) :=
      (integral_prod F hi).symm.trans (integral_prod_symm F hi)
    _ ≤ _ := integral_mono_ae hi.integral_prod_right hg h

end
end SedenionicHopf.GaussianCapture
