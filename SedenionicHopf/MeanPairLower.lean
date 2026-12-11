import SedenionicHopf.MeanPairPoint
import SedenionicHopf.MeanGaussianError
import SedenionicHopf.MeanShell

/-!
# Lower bound for the spectral pairing in Theorem 20.13

Integrating the completed square retains the shell moment. At the chosen
radius the loss from the deconvolution factor is bounded by exp(−π)
times the principal exponential. The pure Gaussian error is absorbed
after integration.
-/

namespace SedenionicHopf.MeanPairLower

open Filter MeasureTheory EuclideanWirtinger GaussianCorrelationConsequences
  BargmannInput MeanPairTerm MeanGaussianTerm WindowDecay
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S R ε B κ μ Q : ℝ} {G : Source n → Source d}

private theorem comparison (hS : 0 < S) (hR : 1 ≤ R) (hu : 1 + (S ^ 2)⁻¹ ≤ 1.1)
    (hg : Good T ε G) (hε : ε ≤ 1) (he : Integrable (error (n := n) S R)) :
    R ^ 2 * Real.exp (-(π * (1 + (S ^ 2)⁻¹) * R ^ 2 / 2)) * MeanShell.mass T S R G ≤
      2 * (∫ ξ, integrand T S R G ξ) + R ^ 2 * (∫ ξ : Source n, error S R ξ) := by
  let l := 1 + (S ^ 2)⁻¹
  let s := fun ξ : Source n => ‖ξ‖ ^ 2 / l ^ 2
  let U := {ξ | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let f := fun ξ => 2 * integrand T S R G ξ + R ^ 2 * error S R ξ
  let w := fun ξ => ‖deconvolved l (field T G) ξ‖ ^ 2
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hR0 := zero_lt_one.trans_le hR
  have hs : Continuous s := by unfold s; fun_prop
  have hU : MeasurableSet U := (measurableSet_le measurable_const hs.measurable).inter
    (measurableSet_le hs.measurable measurable_const)
  have hi := MeanPairPoint.integrable hS hR (by linarith) hg hε
  have hf : Integrable f := (hi.const_mul 2).add (he.const_mul (R ^ 2))
  have hpos (ξ : Source n) : 0 ≤ f ξ :=
    le_trans (mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (MeanCutoff.nonneg _) (DualCutoff.nonneg _))
        (Real.exp_pos _).le)) (sq_nonneg _)) (MeanPairPoint.point T S R G ξ)
  calc
    _ = ∫ ξ in U, R ^ 2 * Real.exp (-(π * l * R ^ 2 / 2)) * ((R ^ 2 - s ξ) * w ξ) := by
      rw [integral_const_mul]
      rfl
    _ ≤ ∫ ξ in U, f ξ := by
      apply integral_mono_of_nonneg _ hf.integrableOn
      · filter_upwards [ae_restrict_mem hU] with ξ hξ
        refine le_trans ?_ (MeanPairPoint.point T S R G ξ)
        rw [← mul_assoc, mul_assoc (R ^ 2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (MeanPairPoint.shell hR0 hl hu ξ hξ) (sq_nonneg _)) (sq_nonneg _)
      · filter_upwards [ae_restrict_mem hU] with ξ hξ
        exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hξ.2) (sq_nonneg _))
    _ ≤ ∫ ξ, f ξ := setIntegral_le_integral hf (Eventually.of_forall hpos)
    _ = _ := by
      unfold f
      rw [integral_add (hi.const_mul 2) (he.const_mul _), integral_const_mul, integral_const_mul]

private theorem scales (hκ : 0 < κ) (hμ : 0 < μ) (hBμ : B = π * μ / 2) :
    ∀ᶠ Q : ℝ in atTop, let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      0 < S ∧ 1 ≤ R ∧ 1 + (S ^ 2)⁻¹ ≤ 1.1 ∧
        Real.exp (-π) * Real.exp (-B * Q) ≤
          Real.exp (-(π * (1 + (S ^ 2)⁻¹) * R ^ 2 / 2)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((μ + 10) / κ ^ 2),
    width_large hκ] with Q hQ ht hS
  intro S R
  have hq := zero_lt_one.trans_le hQ
  have hr : R ^ 2 = μ * Q + 1 := Real.sq_sqrt (by positivity)
  have hb : (μ + 10) * Q ≤ S ^ 2 := by
    rw [show S ^ 2 = κ ^ 2 * Q ^ 3 from width_sq κ hq.le]
    have hd := (div_le_iff₀ (by positivity : 0 < κ ^ 2)).mp ht
    calc
      _ ≤ Q * κ ^ 2 * Q := mul_le_mul_of_nonneg_right hd hq.le
      _ = κ ^ 2 * Q ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide)) (sq_nonneg _)
  have h10 : 10 ≤ S ^ 2 := by linarith [mul_nonneg hμ.le hq.le]
  have hpos : 0 < S ^ 2 := by linarith
  refine ⟨zero_lt_one.trans_le hS, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hr]
    nlinarith
  · linarith [(inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 10)).mpr h10]
  · have hd : (1 + (S ^ 2)⁻¹) * R ^ 2 ≤ μ * Q + 2 := by
      rw [add_mul, one_mul, inv_mul_eq_div]
      linarith [(div_le_one hpos).mpr (by linarith : R ^ 2 ≤ S ^ 2)]
    rw [← Real.exp_add, Real.exp_le_exp, hBμ]
    linarith [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]

/-- A positive normalized shell moment forces a positive real pairing. -/
theorem lower (n : ℕ) {B κ μ c : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (hBμ : B = π * μ / 2) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d} {ε : ℝ},
      let T := Q ^ 2
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let V := (S ^ 2 / 2) ^ n
      Good T ε G → ε ≤ 1 → c * V ≤ MeanShell.mass T S R G →
      b * V * R ^ 2 * Real.exp (-B * Q) ≤ ∫ ξ, integrand T S R G ξ := by
  let δ := c * Real.exp (-π) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [scales hκ hμ hBμ, MeanGaussianError.small n hB hκ hδ] with Q hs he
  intro d G ε T S R V hg hε hm
  obtain ⟨hS,hR,hu,hd⟩ := hs
  obtain ⟨hi,herr⟩ := he R hR
  have hv : 0 ≤ V := by unfold V; positivity
  have h := (mul_le_mul (mul_le_mul_of_nonneg_left hd (sq_nonneg R)) hm
    (mul_nonneg hc.le hv) (by positivity)).trans (comparison hS hR hu hg hε hi)
  have ha := mul_le_mul_of_nonneg_left herr (sq_nonneg R)
  change R ^ 2 * _ ≤ R ^ 2 * (δ * V * Real.exp (-B * Q)) at ha
  change R ^ 2 * (Real.exp (-π) * Real.exp (-B * Q)) * (c * V) ≤
    2 * (∫ ξ, integrand T S R G ξ) + R ^ 2 * (∫ ξ : Source n, error S R ξ) at h
  unfold δ at ha ⊢
  linarith only [h, ha]

end
end SedenionicHopf.MeanPairLower
