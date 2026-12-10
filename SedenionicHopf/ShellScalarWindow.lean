import SedenionicHopf.ShellScalarComparison
import SedenionicHopf.GaussianDensityDifference
import SedenionicHopf.GaussianWindowFourier

/-!
# The normalized scalar Fourier term for the windowed lift

Test the actual trace density against the corrected Schwartz multiplier.
The comparison constant depends only on the original test and dimension.
Its three contributions are the adjustable loss, the frequency second
moment and the squared Plancherel discrepancy divided by that loss.
-/

namespace SedenionicHopf.ShellScalarWindow

open MeasureTheory EuclideanWirtinger FourierPositive FourierScaling GaussianCorrection
  ShellScalarMultiplier BargmannInput BargmannLinearization GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem normalize (n : ℕ) {A H C R S E η δ Y : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hR : 0 < R) (hS : 0 < S) (hη : 0 < η)
    (hδ : δ ≤ (E * S ^ n) ^ 2) (h : R ^ (2*n) *
      ((A - H * η) * (S ^ 2 / 2) ^ n -
        C * R ^ 2 * (n / (2 * π * S ^ 2) * (S ^ 2 / 2) ^ n) - H / η * δ) ≤ Y) :
    R ^ (2*n) * (A - (H + C * n / (2 * π) + H * 2 ^ n) *
      (η + R ^ 2 / S ^ 2 + E ^ 2 / η)) ≤ ((S ^ 2 / 2) ^ n)⁻¹ * Y := by
  let K := H + C * n / (2 * π) + H * 2 ^ n
  have hp : 0 ≤ C * n / (2 * π) := by positivity
  have hp' : 0 ≤ H * 2 ^ n := by positivity
  have hk : H ≤ K := by unfold K; linarith only [hp, hp']
  have hk' : C * n / (2 * π) ≤ K := by unfold K; linarith only [hH, hp']
  have hk'' : H * 2 ^ n ≤ K := le_add_of_nonneg_left (add_nonneg hH hp)
  have hV : 0 < (S ^ 2 / 2) ^ n := by positivity
  have he : (E * S ^ n) ^ 2 = 2 ^ n * E ^ 2 * (S ^ 2 / 2) ^ n := by
    rw [div_pow, mul_pow, ← pow_mul S n 2, Nat.mul_comm n 2, pow_mul S 2 n]
    field_simp
    ring
  rw [le_inv_mul_iff₀ hV]
  refine le_trans ?_ h
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (S ^ 2 / 2) ^ n * (A - (H * η + (C * n / (2 * π)) * (R ^ 2 / S ^ 2) +
        H * 2 ^ n * (E ^ 2 / η))) := by
      apply mul_le_mul_of_nonneg_left _ hV.le
      apply sub_le_sub_left
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hk hη.le)
        (mul_le_mul_of_nonneg_right hk' (by positivity))) (mul_le_mul_of_nonneg_right hk''
          (by positivity))
    _ = (A - H * η) * (S ^ 2 / 2) ^ n -
        C * R ^ 2 * (n / (2 * π * S ^ 2) * (S ^ 2 / 2) ^ n) -
        H / η * (E * S ^ n) ^ 2 := by
      rw [he]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hδ (div_nonneg hH hη.le)) _

/-- With η = Q⁻² and R² = μQ + t, the comparison costs O(Q⁻²)
after removing the factor R^(2n). No restriction on k is needed here. -/
theorem bound {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (har : ∀ x, (a x).im = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d : ℕ} {G : Source n → Source d} {T S R ε η : ℝ},
      0 < T → 0 < S → ∀ hR : 0 < R, Good T ε G → 0 ≤ ε → ε ≤ 1 → 0 < η → ∀ k : ℕ,
        let φ := corrected (dilate a R hR) (1 + (S ^ 2)⁻¹) k
        let b := traceDensity T S G
        R ^ (2*n) * ((𝓕 a 0).re -
          K * (η + R ^ 2 / S ^ 2 + (errorBound n T S ε + ε) ^ 2 / η)) ≤
          ((S ^ 2 / 2) ^ n)⁻¹ * ∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (b x : ℂ)) ξ‖ ^ 2 := by
  have hm := mass_nonneg a
  have hc := second_nonneg a
  refine ⟨mass a + second a * n / (2 * π) + mass a * 2 ^ n, by positivity, ?_⟩
  intro d G T S R ε η hT hS hR hg h0 hε hη k φ b
  have hlam : 0 < 1 + (S ^ 2)⁻¹ := by positivity
  have hb : Integrable b := Chapter20GaussianCorrelation.integrable_density
    (ComplexStructure.canonical n) hlam (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  obtain ⟨hw,hw'⟩ := GaussianWindowFourier.mass n hS
  obtain ⟨hu,hu'⟩ := GaussianWindowFourier.second_moment n hS
  obtain ⟨hi,hd⟩ := GaussianDensityDifference.bound hS hT hg h0 hε
  have hl := ShellScalarComparison.lower ha har hlam hR hη k
    (w := 𝓕 (fun x : Source n => (W S x : ℂ))) hb.ofReal hw hu hi
  rw [BargmannInput.dim, hw', hu'] at hl
  exact normalize n hm hc hR hS hη hd hl

end
end SedenionicHopf.ShellScalarWindow
