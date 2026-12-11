import SedenionicHopf.GaussianCapture
import SedenionicHopf.GlobalOverlap
import SedenionicHopf.DualCorrelation

/-!
# The global patch estimate in Theorem 20.14

Integrating the second correlation identity over a displacement ball
controls the deconvolved spectrum on the frequency ball. The spatial
bound is linear in window volume in every complex dimension.
-/

namespace SedenionicHopf.Chapter20GlobalPatch

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  WindowDecay ExponentialAbsorption
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T ε S R l : ℝ} {G : Source n → Source d}

/-- The comparison of spectral and physical energy at a fixed scale. -/
theorem comparison (hT : 0 ≤ T) (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    (hg : Good T ε G) (hε : ε ≤ 1) :
    GaussianCapture.mass n *
      (∫ ξ in closedBall (0 : Source n) (2*R), ‖deconvolved l (field T G) ξ‖^2) ≤
      ∫ h in ball (0 : Source n) (5*R), ∫ x, traceOverlap l (field T G)
        (x + (1/2:ℝ) • h) (x - (1/2:ℝ) • h) := by
  let cs := ComplexStructure.canonical n
  let K := correlation cs l (field T G)
  let D := deconvolved l (field T G)
  have hp := zero_lt_one.trans_le hl
  have hi := BargmannInput.integrable hg hε
  have hb : Integrable (density l (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density cs hp hi
  have hD : Continuous D := Continuous.mul (by fun_prop)
    (FourierPositive.continuous_transform hb.ofReal)
  have hm : Integrable (fun ξ => ‖D ξ‖^2) :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved cs hp hi hT
  have hk : Integrable (fun h => ∫ x, ‖K h x‖^2) :=
    (DualCorrelation.regular hp hg hε).1.integral_prod_left
  simp only [K, correlation_norm_sq] at hk
  refine GaussianCapture.bound hR hl hu (hD.norm.pow 2) (fun _ => sq_nonneg _)
    hk.integrableOn ?_
  filter_upwards with h
  refine le_trans ?_ (Chapter20GaussianCorrelation.correlation_integral_eq cs hp
    (G := fun w j => G w j) hi hT h).symm.le
  let a (ξ : Source n) := Real.exp (-π*l*‖h + (1/l) • cs.J ξ‖^2)
  have ha : Continuous a := by
    have hc := cs.J.continuous
    unfold a
    fun_prop
  have ha' : Integrable (fun ξ => ‖D ξ‖^2 * a ξ) := by
    refine hm.mono' ((hD.norm.pow 2).mul ha).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hp.le) (sq_nonneg _)
  exact setIntegral_le_integral ha' (Eventually.of_forall fun ξ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Equation `patchglobal33`. The target dimension and lift vary after
the constant and the threshold have been fixed. -/
theorem patchglobal33 (n : ℕ) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B * Q)) G →
      (∫ ξ in closedBall (0 : Source n) (2*R), ‖deconvolved l (field (Q^2) G) ξ‖^2)
        ≤ A * (S^2/2)^n := by
  obtain ⟨K,hK,hp⟩ := GlobalOverlap.physical n hB hκ hμ C p
  have hm := GaussianCapture.mass_pos n
  refine ⟨K / GaussianCapture.mass n, div_pos hK hm, ?_⟩
  filter_upwards [hp, width_large hκ, eventually_gt_atTop (0 : ℝ),
    eventually_pow_mul_exp_le C p hB] with Q hh hS hQ hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R S l hg
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hu : l ≤ 2 := by
    unfold l S
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hS (n := 2))]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ (GaussianCapture.mass n)]
  exact (comparison (sq_nonneg _) hr hl hu hg hε).trans (hh hg)

end
end SedenionicHopf.Chapter20GlobalPatch
