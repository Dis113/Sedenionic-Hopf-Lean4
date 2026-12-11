import SedenionicHopf.Chapter20WeightedCorrelation
import SedenionicHopf.DualCorrelation
import SedenionicHopf.RestrictGaussian

/-!
# A Gaussian window on the displacement ball

On the 5R ball of displacements the squared physical window is bounded
by a constant times the polynomial weight of the first-moment argument.
The comparison is uniform over all window centers.
-/

namespace SedenionicHopf.CapPhysical

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Chapter20WeightedCorrelation WindowDecay GaussianWindowNorms RestrictGaussian
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ}

private def coeff (m : ℕ) : ℝ := 74^m * ((m.factorial : ℝ) * Real.exp 1)

private theorem pos (m : ℕ) : 0 < coeff m :=
  mul_pos (by positivity) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Real.exp_pos _))

private theorem profile (m : ℕ) (t : ℝ) :
    Real.exp (-2*π*t^2) * (6 + t) ^ (2*m) ≤ coeff m := by
  have hf : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1+t^2) (by positivity) m)
  have h : (6+t)^2 ≤ 74 * (1+t^2) := by nlinarith [sq_nonneg (t-6)]
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h m)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, mul_left_comm, coeff]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_) (by positivity)
  rw [← mul_assoc, ← Real.exp_add, mul_comm _ (m.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg t), sq_nonneg t])) hf.le

private theorem window (m : ℕ) (hR : 0 < R) (y x h : Source n)
    (hh : h ∈ ball 0 (5*R)) :
    W R (x-y)^2 ≤ coeff m * spatial m R y x h := by
  let t := ‖x-y‖ / R
  have ht : 0 ≤ t := by unfold t; positivity
  have he : W R (x-y)^2 = Real.exp (-2*π*t^2) := by
    rw [W, sq, ← Real.exp_add]
    congr 1
    unfold t
    ring
  have hdist : 1 + (‖y-x‖ + ‖h‖) / R ≤ 6 + t := by
    rw [norm_sub_rev y, add_div]
    have hh' : ‖h‖/R ≤ 5 := (div_le_iff₀ hR).mpr (mem_ball_zero_iff.mp hh).le
    unfold t
    linarith
  rw [he, spatial, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdist _) (Real.exp_pos _).le).trans
    (profile m t)

private theorem compare {K : Source n → Source n → ℂ} (hc : Continuous (Function.uncurry K))
    (hi : Integrable (fun p : Source n × Source n => ‖K p.1 p.2‖^2) (volume.prod volume))
    (m : ℕ) (hR : 0 < R) (y : Source n) :
    let f := fun h => ∫ x, ‖localize R (K h) y x‖^2
    IntegrableOn f (ball 0 (5*R)) ∧
      (∫ h in ball 0 (5*R), f h) ≤ coeff m * ∫ h, ∫ x, ‖K h x‖^2 * spatial m R y x h := by
  intro f
  let u := fun p : Source n × Source n => ‖localize R (K p.1) y p.2‖^2
  let v := fun p : Source n × Source n => ‖K p.1 p.2‖^2 * spatial m R y p.2 p.1
  have hu (p : Source n × Source n) : u p = W R (p.2-y)^2 * ‖K p.1 p.2‖^2 := by
    unfold u
    rw [localize, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have huc : Continuous u := by
    simp_rw [funext hu]
    exact Continuous.mul (by unfold W; fun_prop) (hc.norm.pow 2)
  have hvc : Continuous v := by
    unfold v spatial
    exact (hc.norm.pow 2).mul (Continuous.inv₀ (by fun_prop) (fun _ => by positivity))
  have hpos (p : Source n × Source n) : 0 ≤ v p := by unfold v spatial; positivity
  have hui : Integrable u (volume.prod volume) := by
    refine hi.mono' huc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _ : 0 ≤ u p)]
    change u p ≤ _
    rw [hu, W]
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le ?_)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _))
  have hvi : Integrable v (volume.prod volume) := by
    refine hi.mono' hvc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (hpos p)]
    exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  refine ⟨hui.integral_prod_left.integrableOn,?_⟩
  let B := ball (0 : Source n) (5*R)
  have hur : Integrable u ((volume.restrict B).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hui.restrict
  change (∫ h in B, ∫ x, u (h,x)) ≤ coeff m * ∫ h, ∫ x, v (h,x)
  rw [← integral_prod u hur, ← integral_prod v hvi, Measure.restrict_prod_eq_prod_univ,
    ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := B ×ˢ Set.univ)
    (hvi.const_mul (coeff m)) (Eventually.of_forall fun p => mul_nonneg (pos m).le (hpos p)))
  refine setIntegral_mono_on hui.integrableOn (hvi.const_mul _).integrableOn
    (measurableSet_ball.prod MeasurableSet.univ) ?_
  intro p hp
  rw [hu]
  unfold v
  rw [mul_comm (‖K p.1 p.2‖^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (window m hR _ _ _ hp.1) (sq_nonneg _)

/-- Integrated physical bound for the localized correlation, uniform in y. -/
theorem physical (n : ℕ) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B * Q)) G → ∀ y : Source n,
      let f := fun h => ∫ x, ‖localize R (correlation (ComplexStructure.canonical n) l
        (field (Q^2) G) h) y x‖^2
      IntegrableOn f (ball 0 (5*R)) ∧ (∫ h in ball 0 (5*R), f h) ≤ K * R^(2*n) := by
  let m := 2*n+1
  obtain ⟨L,hL,hw⟩ := weighted n (show 2*n < m from Nat.lt_succ_self _) hB hκ hμ C p
  refine ⟨coeff m * (1+L), mul_pos (pos m) (by positivity),?_⟩
  filter_upwards [hw, eventually_gt_atTop (0 : ℝ),
    ExponentialAbsorption.eventually_pow_mul_exp_le C p hB] with Q h hQ hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R S l hg y f
  have hr : 0 < R := by unfold R; positivity
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨hi,hc⟩ := DualCorrelation.regular hl hg hε
  obtain ⟨hfi,hb⟩ := compare hc hi m hr y
  rw [mul_assoc (coeff m)]
  exact ⟨hfi,hb.trans (mul_le_mul_of_nonneg_left ((h hg y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))) (pos m).le)⟩

end
end SedenionicHopf.CapPhysical
