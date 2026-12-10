import SedenionicHopf.WindowNorm
import SedenionicHopf.WindowTail
import SedenionicHopf.SlopeIntegral

/-!
# Returning from the windowed potential to the trace energy

Use the triangle inequality on the same annulus as the spectral lower
bound. This keeps the leading multiplier unchanged.
-/

namespace SedenionicHopf.WindowTailBound

open MeasureTheory EuclideanWirtinger ControlledHolomorphicGauge GaussianCutoff
  GaussianWindowNorms BargmannInput BargmannLinearization WindowNorm SlopeIntegral
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {S T R x y ε : ℝ}

private theorem combine {A : Set (Source n)} {b u : Source n → ℂ}
    (hA : MeasurableSet A) (hb : Continuous b) (hu : Continuous u)
    (ht : IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) A ∧
      Real.sqrt (∫ ξ in A, ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) ≤ y)
    (hx : Bound A (fun ξ => π ^ 2 * ‖ξ‖ ^ 2 * ‖u ξ‖) x) :
    π ^ 2 * Real.sqrt (∫ ξ in A, ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2) ≤ x + π ^ 2 * y := by
  have ht' : Bound A (fun ξ => ‖ξ‖ ^ 2 * ‖b ξ - u ξ‖) y := by
    refine ⟨by fun_prop, fun ξ => by positivity, ?_⟩
    simpa only [mul_pow, ← pow_mul] using ht
  have h : Bound A (fun ξ => π ^ 2 * (‖ξ‖ ^ 2 * ‖b ξ‖)) (x + π ^ 2 * y) := by
    refine dominate hA (WindowNorm.add hx (scale (sq_nonneg π) ht')) (by fun_prop)
      (fun ξ => by positivity) ?_
    intro ξ _
    rw [mul_assoc (π ^ 2) (‖ξ‖ ^ 2) (‖u ξ‖), ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (le_of_eq (congrArg norm (add_sub_cancel _ _).symm)).trans (norm_add_le _ _)
  have hh := h.2.2.2
  simp_rw [mul_pow, ← pow_mul] at hh
  rw [integral_const_mul, Real.sqrt_mul (by positivity)] at hh
  simpa [pow_mul π 2 2, Real.sqrt_sq (sq_nonneg π)] using hh

/-- Combine the potential bound with the two conclusions of
`WindowTail.negligible`, undoing the volume normalization of the energy. -/
theorem energy_le (hS : 0 < S) (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) :
    let lam := 1 + (S ^ 2)⁻¹
    let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
    let A := {ξ : Source n | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}
    let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
    let u := 𝓕 (fun x => (↑(W S x * theta T x * potentialError G x) : ℂ))
    (IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) A ∧
      Real.sqrt (∫ ξ in A, ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) ≤ y) →
    Bound A (fun ξ => π ^ 2 * ‖ξ‖ ^ 2 * ‖u ξ‖) x →
    π ^ 2 * Real.sqrt ((S ^ 2 / 2) ^ n) * Real.sqrt (energy T S R G) ≤ x + π ^ 2 * y := by
  intro lam s A b u ht hx
  have hm : Measurable s := by unfold s; fun_prop
  have hA : MeasurableSet A := (measurableSet_le measurable_const hm).inter
    (measurableSet_le hm measurable_const)
  have hb : Continuous b := by
    have hi : Integrable (traceDensity T S G) :=
      Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n)
        (by positivity : 0 < 1 + (S ^ 2)⁻¹) (G := fun w j => G w j)
        (BargmannInput.integrable hg hε)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hi.ofReal
  have hu : Continuous u := by
    have hi : Integrable (fun x => W S x * theta T x * potentialError G x) := by
      simp_rw [mul_assoc]
      have hw : Continuous (W (n := n) S) := by unfold W; fun_prop
      exact (hw.mul (smooth_mul hT (BargmannInput.smooth hg)).continuous).integrable_of_hasCompactSupport
        (compact_mul hT _).mul_left
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hi.ofReal
  have h := combine hA hb hu ht hx
  have hv : 0 < (S ^ 2 / 2) ^ n := by positivity
  unfold energy
  dsimp only
  rw [mul_assoc, ← Real.sqrt_mul hv.le, mul_inv_cancel_left₀ hv.ne']
  exact h

end
end SedenionicHopf.WindowTailBound
