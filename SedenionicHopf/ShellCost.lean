import SedenionicHopf.ShellScalarWindow
import SedenionicHopf.ShellTestedMass
import SedenionicHopf.ShellExpansion

/-!
# Uniform frequency cost near the first change of sign

The proof uses the original test at the rotated frequency. It works
also for tests without radial symmetry. All coefficients are chosen
before the polynomial bound on the local lift.
-/

namespace SedenionicHopf.ShellCost

open Filter MeasureTheory FourierPositive EuclideanWirtinger
  BargmannInput BargmannLinearization WindowDecay ShellScales
  GaussianCorrectionMass ExponentialAbsorption ShellTestedMass
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {κ t : ℝ}

/-- No radiality hypothesis. The same bound holds for all lifts and
all radii realizing the radius offset. Only the threshold depends on
the coefficient C and degree p of the lift estimate. -/
theorem uniform (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : FourierTestMargin.exponent a < π / (32 * κ ^ 2)) (ht : 0 ≤ t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ}, Q ^ n = (d : ℝ) → ∀ (G : Source n → Source d) (R : ℝ),
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-FourierTestMargin.exponent a * Q)) G →
      0 < R → R ^ 2 = squaredLength a * Q + t →
      n * (a 0).re * t / (squaredLength a * Q) - L / Q ^ 2 ≤
        ShellSplit.shell a (Q ^ 2) (width κ Q) R G := by
  let μ := squaredLength a
  let k := 3 * n + 1
  have hμ : 0 < μ := length_pos ha h0
  have hB := FourierTestMargin.exponent_pos ha h0
  have hrate : π * μ / 2 < π / (32 * κ ^ 2) := (exponent_eq a) ▸ hr
  obtain ⟨K,hK,hscalar⟩ := ShellScalarWindow.bound ha har
  refine ⟨ShellExpansion.loss n (a 0).re K (coefficient a n k κ μ) μ t κ,
    ShellExpansion.loss_nonneg n (origin_nonneg ha) hK
      (coefficient_nonneg a n k κ hμ) hμ ht κ, ?_⟩
  intro C hC p
  filter_upwards [small_errors n p C hB hκ hr,
    ShellSplit.upper ha hsign p hC hμ hκ hrate t] with Q h hu
  obtain ⟨hQ,hS,hε,hε',hH⟩ := h
  intro d hd G R hg hR hr'
  have hq := zero_lt_one.trans_le hQ
  have hT : 0 < Q ^ 2 := by positivity
  have hd' : 0 < (d : ℝ) := hd ▸ pow_pos hq n
  letI : NeZero d := ⟨by exact_mod_cast hd'.ne'⟩
  let S := width κ Q
  let ε := C * Q ^ p * Real.exp (-FourierTestMargin.exponent a * Q)
  have he : 0 ≤ ε := by unfold ε; positivity
  have hs := width_sq κ hq.le
  have hlo := scalar_loss hQ hκ ht hr' hs (errorBound_nonneg n (Q^2) S ε) he hH hε'
  have hi := hscalar hT (zero_lt_one.trans_le hS) hR hg he hε
    (by positivity : 0 < (Q ^ 2)⁻¹) k
  have hm := transfer ha hT hg hε hS hs hQ hμ hR
    (by rw [hr']; exact le_add_of_nonneg_right ht) (le_refl k)
  have hg' : Good (Q ^ 2) (C * Q ^ p * Real.exp (-(π * μ / 2) * Q)) G := by
    rw [exponent_eq] at hg
    exact hg
  exact ShellExpansion.compare (I := scalar a G (Q^2) S R hR k)
    (M := tested a G (Q^2) S R hR) hQ hd hμ ht hκ hr' h0.le
    (length_eq ha h0) hK hlo hi hm (hu G R hg' hR hr')

/-- The conventional numerator over R² from the same comparison. -/
theorem dimension (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : FourierTestMargin.exponent a < π / (32 * κ ^ 2)) (ht : 0 ≤ t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ (G : Source n → Source d) (R : ℝ), let Q := dimensionScale n d
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-FourierTestMargin.exponent a * Q)) G →
      0 < R → R ^ 2 = squaredLength a * Q + t →
      (n * (a 0).re * t - L / Q) / R ^ 2 ≤
        ShellSplit.shell a (Q ^ 2) (width κ Q) R G := by
  obtain ⟨L,hL,h⟩ := uniform ha h0 har hsign hκ hr ht
  have hμ := length_pos ha h0
  have hq := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨(squaredLength a + t) * L, by positivity, fun C hC p => ?_⟩
  filter_upwards [hq.eventually (eventually_ge_atTop 1), hq.eventually (h C hC p)]
    with d hQ hd
  intro G R Q hg hR he
  exact ShellExpansion.manuscript hQ hμ ht he (origin_nonneg ha) hL
    (hd (dimension_eq n d) G R hg hR he)

end
end SedenionicHopf.ShellCost
