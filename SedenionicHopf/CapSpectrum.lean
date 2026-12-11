import SedenionicHopf.GaussianCapture
import SedenionicHopf.CapPhysical
import SedenionicHopf.CapModulation

/-!
# Weighted spectrum of the localized trace

Averaging the shifted identity on the displacement ball recovers a fixed
fraction of the weighted energy, uniformly over all physical centers.
-/

namespace SedenionicHopf.CapSpectrum

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  RestrictGaussian BargmannLinearization WindowDecay ExponentialAbsorption
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem loss {n : ℕ} {R : ℝ} {h : Source n} (hr : 0 < R)
    (hh : h ∈ ball 0 (5*R)) :
    Real.exp (π*‖h‖^2/(2*R^2)) ≤ Real.exp (25*π/2) := by
  rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hh).le 2
  linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]

/-- The localized counterpart of the global patch bound. The window
volume in this estimate is of order R^(2n), independently of its center. -/
theorem bound (n : ℕ) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      let b := fun x => (traceDensity (Q^2) S G x : ℂ)
      Good (Q^2) (C * Q^p * Real.exp (-B * Q)) G → ∀ y : Source n,
      (∫ ξ in closedBall (0 : Source n) (2*R),
        ‖𝓕 (localize R b y) ξ‖^2 * Real.exp (π * ‖ξ‖^2 / l)) ≤ A * R^(2*n) := by
  obtain ⟨K,hK,hp⟩ := CapPhysical.physical n hB hκ hμ C p
  let M := Real.exp (25*π/2)
  have hM : 0 < M := Real.exp_pos _
  have hm := GaussianCapture.mass_pos n
  refine ⟨M*K / GaussianCapture.mass n, div_pos (mul_pos hM hK) hm, ?_⟩
  filter_upwards [hp, width_large hκ, eventually_gt_atTop (0 : ℝ),
    eventually_pow_mul_exp_le C p hB] with Q hh hS hQ hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R S l b hg y
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hr := zero_lt_one.trans_le hR
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hu : l ≤ 2 := by
    unfold l S
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hS (n := 2))]
  have hb : Integrable b := (Chapter20GaussianCorrelation.integrable_density
    (ComplexStructure.canonical n) (zero_lt_one.trans_le hl)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε)).ofReal
  have hc : Continuous (𝓕 (localize R b y)) :=
    FourierPositive.continuous_transform (RestrictPhysical.integrable R hb y)
  obtain ⟨hi,he⟩ := hh hg y
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ (GaussianCapture.mass n)]
  refine (GaussianCapture.bound hR hl hu ((hc.norm.pow 2).mul (by fun_prop))
    (fun ξ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hi.const_mul M) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with h ha
    obtain ⟨hint,heq⟩ := CapModulation.integral (sq_nonneg Q) hS hr hg hε h y
    refine (setIntegral_le_integral hint (Eventually.of_forall fun ξ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)).trans
        (heq.trans_le ?_)
    exact mul_le_mul_of_nonneg_right (loss hr ha) (integral_nonneg fun _ => sq_nonneg _)
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left he hM.le

end
end SedenionicHopf.CapSpectrum
