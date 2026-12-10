import SedenionicHopf.GaussianDensityDifference
import SedenionicHopf.GaussianLowMass
import SedenionicHopf.GaussianLowDecay

/-!
# Low-frequency mass in the proof of Lemma 20.10

Use Plancherel for the trace error, an exact tilted Gaussian integral,
and the exponential budget on s ≤ R²/2. The untested mass has an
explicit O(Q⁻³) surplus. This is only the low-frequency part of the
shell argument.
-/

namespace SedenionicHopf.Chapter20LowFrequency

open Filter MeasureTheory EuclideanWirtinger BargmannInput BargmannLinearization
  WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem surplus (n : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    (1 + (S ^ 2)⁻¹) * (1 + ((2 ^ n - 1) / 2) / S ^ 2) + 1 / S ^ 2 ≤
      1 + (2 ^ n + 1) / S ^ 2 := by
  have hp := zero_lt_one.trans_le hS
  have hn : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h1 : 0 ≤ ((2 ^ n - 1) / 2) / S ^ 2 :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hn) (by norm_num)) (sq_nonneg _)
  have h2 : (S ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS)
  have h := mul_le_of_le_one_left h1 h2
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Uniform in R satisfying the specified scale, in d and in all admissible
lifts. The integrability assertion applies to the actual Fourier integral. -/
theorem low_mass (n : ℕ) [NeZero n] (p : ℕ) {C μ κ : ℝ}
    (hC : 0 ≤ C) (hμ : 0 < μ) (hκ : 0 < κ)
    (hr : π * μ / 2 < π / (32 * κ ^ 2)) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (G : Source n → Source d) (R : ℝ),
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-(π * μ / 2) * Q)) G → R ^ 2 = μ * Q + t →
      let S := width κ Q
      let lam := 1 + (S ^ 2)⁻¹
      let U := {ξ : Source n | ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2 / 2}
      let b := 𝓕 (fun x => (traceDensity (Q ^ 2) S G x : ℂ))
      IntegrableOn (fun ξ => Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) U ∧
        ((S ^ 2 / 2) ^ n)⁻¹ * (∫ ξ in U, Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) ≤
          1 + (2 ^ n + 1) / (κ ^ 2 * Q ^ 3) := by
  filter_upwards [negligible n p 0 C (by positivity : 0 < π * μ / 2) hκ hr,
    GaussianLowDecay.budget n p hC hμ hκ hr t] with Q h he
  obtain ⟨hQ,hS,hε,_⟩ := h
  intro d G R hg hR S lam U b
  let ε := C * Q ^ p * Real.exp (-(π * μ / 2) * Q)
  have hq := zero_lt_one.trans_le hQ
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hT : 0 < Q ^ 2 := by positivity
  have h0 : 0 ≤ ε := by unfold ε; positivity
  have hc : Continuous b := by
    have hi : Integrable (traceDensity (Q ^ 2) S G) :=
      Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n)
        (by positivity : 0 < 1 + (S ^ 2)⁻¹) (G := fun w j => G w j)
        (BargmannInput.integrable hg hε)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hi.ofReal
  obtain ⟨hi,hd⟩ := GaussianDensityDifference.bound hs hT hg h0 hε
  have hδ : 0 ≤ (errorBound n (Q ^ 2) S ε + ε) * S ^ n :=
    mul_nonneg (add_nonneg (errorBound_nonneg _ _ _ _) h0) (pow_nonneg hs.le _)
  obtain ⟨hi',hm⟩ := GaussianLowMass.integrableOn_and_bound n (R := R) hs hδ
    (by positivity : 0 < (S ^ 2)⁻¹) hc hi hd
  rw [inv_inv] at hm
  refine ⟨hi', ?_⟩
  rw [← width_sq κ hq.le]
  exact hm.trans ((add_le_add (le_refl _) (he R hR)).trans (surplus n hS))

end
end SedenionicHopf.Chapter20LowFrequency
