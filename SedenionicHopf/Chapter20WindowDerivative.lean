import SedenionicHopf.WindowBand
import SedenionicHopf.WindowTailBound
import SedenionicHopf.WindowCommutator

/-!
# Equation windowder33 of Theorem 20.11

Compare the spectrum of the actual Bargmann trace with the weighted
Hilbert–Schmidt discrepancy of the represented map. The spectral energy
in SlopeIntegral is divided by V, hence the factor √V on the left.
-/

namespace SedenionicHopf.Chapter20WindowDerivative

open Filter MeasureTheory Metric EuclideanWirtinger GaussianWindowNorms
  WindowDecay BargmannInput MetricDiscrepancy SlopeIntegral
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem normalize {Q C L V X M E : ℝ} {p j : ℕ}
    (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hL : 0 ≤ L) (hV : 1 ≤ V) (hE : 0 ≤ E)
    (h : π ^ 2 * Real.sqrt V * Real.sqrt X ≤
      π * Real.sqrt M + L / (Q * Real.sqrt Q) * (π * Real.sqrt M +
        (Q⁻¹) ^ (p + 2 + j) * (π ^ 2 * Q ^ 2 * (C * Q ^ p * E) * Real.sqrt V)) +
      π ^ 2 * ((Q⁻¹) ^ j * E)) :
    π * Real.sqrt V * Real.sqrt X ≤
      (1 + L / (Q * Real.sqrt Q)) * Real.sqrt M +
      π * (L * C + 1) * Real.sqrt V * (Q⁻¹) ^ j * E := by
  have hq := zero_lt_one.trans_le hQ
  have hv := Real.one_le_sqrt.mpr hV
  have hl : L / (Q * Real.sqrt Q) ≤ L :=
    div_le_self hL (one_le_mul_of_one_le_of_one_le hQ (Real.one_le_sqrt.mpr hQ))
  have he : (Q⁻¹) ^ (p + 2 + j) * (π ^ 2 * Q ^ 2 * (C * Q ^ p * E) * Real.sqrt V) =
      π ^ 2 * C * Real.sqrt V * ((Q⁻¹) ^ j * E) := by
    rw [pow_add, pow_add, inv_pow, inv_pow]
    field_simp
    ring
  rw [he, mul_add (L / _)] at h
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [← mul_assoc π, ← mul_assoc π, ← sq]
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ π ^ 2 * C * Real.sqrt V * ((Q⁻¹) ^ j * E) by positivity)
  have h2 := le_mul_of_one_le_left (show 0 ≤ π ^ 2 * ((Q⁻¹) ^ j * E) by positivity) hv
  exact (add_le_add (add_le_add le_rfl (add_le_add le_rfl h1)) h2).trans_eq (by ring)

/-- Arbitrary fixed polynomial saving in the additive error. The
threshold is independent of the map and the dimension of its target. -/
theorem uniform (n : ℕ) [NeZero n] {B κ μ t : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) (hμ : 0 < μ) (ht : 0 ≤ t)
    (C : ℝ) (hC : 0 ≤ C) (p j : ℕ) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (G : Source n → Source d)
      (f : Source n → Projectivization ℂ (Source d)) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      let V := (S ^ 2 / 2) ^ n
      ∀ hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
      IntegrableOn (fun y => W S y ^ 2 * hs f y ^ 2) (ball 0 T) → R ^ 2 = μ * Q + t →
      π * Real.sqrt V * Real.sqrt (energy T S R G) ≤
        (1 + L / (Q * Real.sqrt Q)) *
          Real.sqrt (∫ y in ball (0 : Source n) T, W S y ^ 2 * hs f y ^ 2) +
        K * Real.sqrt V * (Q⁻¹) ^ j * Real.exp (-B * Q) := by
  let m := p + 2 + j
  obtain ⟨A,hA,hd⟩ := WindowDerivatives.uniform n (2 * (m + 1)) hκ
  let Z := 4 / (π * Real.sqrt (μ / 3)) + 1 / (π ^ 2 * (μ / 3))
  let D := WindowStep.factor n * Z
  let L := D * WindowIteration.cost A D m
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hD := mul_nonneg (WindowStep.factor_nonneg n) hZ
  have hL : 0 ≤ L := mul_nonneg hD (WindowIteration.cost_nonneg hA.le hD _)
  refine ⟨L,π * (L * C + 1),hL,by positivity,?_⟩
  have hw : Tendsto (fun Q : ℝ => width κ Q) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop hκ
  filter_upwards [WindowTail.negligible n C p j hB hκ hr hμ ht,
    ShellScales.small_errors n p C hB hκ hr, eventually_ge_atTop (8 * (μ + t)),
    hw.eventually (eventually_ge_atTop 2)] with Q htail he hu hw'
  intro d G f R T S V hg hrep hi hR
  obtain ⟨hQ,hS,hε,_⟩ := he
  have hp := zero_lt_one.trans_le hQ
  have hs := zero_lt_one.trans_le hS
  have hv : 1 ≤ V := by
    apply one_le_pow₀
    have h2 : 2 ≤ S := hw'
    nlinarith
  have hb := WindowCommutator.iterate (κ := κ) (G := G) (f := f) m hQ hs
    (by positivity : 0 ≤ C * Q ^ p * Real.exp (-B * Q)) hZ hA.le
    (WindowBand.measurable n S R) (WindowBand.bounds hQ hS hμ ht hR hu)
    (hd Q hQ) hg hrep hi
  exact normalize (p := p) (j := j) hQ hC hL hv (Real.exp_pos _).le
    (WindowTailBound.energy_le (R := R) hs (by positivity) hg hε (htail G R hg hR) hb)

/-- Equation windowder33, on the same expanded annulus as in the
spectral estimate, at the order used for the local slope bound. -/
theorem windowder33 (n : ℕ) [NeZero n] {B κ μ t : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) (hμ : 0 < μ) (ht : 0 ≤ t)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (G : Source n → Source d)
      (f : Source n → Projectivization ℂ (Source d)) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      let V := (S ^ 2 / 2) ^ n
      ∀ hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
      IntegrableOn (fun y => W S y ^ 2 * hs f y ^ 2) (ball 0 T) → R ^ 2 = μ * Q + t →
      π * Real.sqrt V * Real.sqrt (energy T S R G) ≤
        (1 + L / (Q * Real.sqrt Q)) *
          Real.sqrt (∫ y in ball (0 : Source n) T, W S y ^ 2 * hs f y ^ 2) +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) := by
  simpa only [pow_one] using uniform n hB hκ hr hμ ht C hC p 1

end
end SedenionicHopf.Chapter20WindowDerivative
