import SedenionicHopf.Chapter20Shell
import SedenionicHopf.SlopeTaylor
import SedenionicHopf.SlopeMultiplier
import SedenionicHopf.SlopeIntegral

/-!
# The spectral lower bound in the proof of Theorem 20.11

Apply Lemma 20.10 at t = 1/π. The leading coefficient in the
annular energy is 2 n a(0) / (-a'(1)). This statement concerns
the trace spectrum. Passing to the metric error still needs the
window derivative estimate.
-/

namespace SedenionicHopf.Chapter20SlopeEnergy

open Filter MeasureTheory EuclideanWirtinger FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput SlopeIntegral
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
  {r : ℝ → ℝ} {κ : ℝ}

private theorem divide {x y c L C Q R E b : ℝ}
    (hy : 0 < y) (hc : 0 ≤ c) (he : c * y = x)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hQ : 0 < Q) (hR : 0 < R)
    (h : (x - L / Q) / R ^ 2 ≤ Real.exp b / R ^ 6 * (y + C / Q) * E) :
    (c - (L + c * C) / y / Q) * R ^ 4 * Real.exp (-b) ≤ E := by
  let D := (L + c * C) / y
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : D * y = L + c * C := div_mul_cancel₀ _ hy.ne'
  have hm : (c - D / Q) * (y + C / Q) ≤ x - L / Q := by
    rw [show (c - D / Q) * (y + C / Q) =
      c * y + (c * C - D * y) / Q - D * C / Q ^ 2 by ring, he, hd]
    rw [show c * C - (L + c * C) = -L by ring, neg_div, ← sub_eq_add_neg]
    exact sub_le_self _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.exp b / R ^ 6 * (y + C / Q))
  refine le_trans ?_ h
  apply le_trans _ (div_le_div_of_nonneg_right hm (sq_nonneg R))
  change Real.exp b / R ^ 6 * (y + C / Q) *
    ((c - D / Q) * R ^ 4 * Real.exp (-b)) ≤ _
  rw [Real.exp_neg]
  apply le_of_eq
  field_simp
  ring

/-- Lower bound on the expanded annulus for every controlled lift.
No commutator, window derivative bound, or metric estimate is assumed. -/
theorem energy_lower (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ (G : Source n → Source d) (R : ℝ), let Q := dimensionScale n d
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-exponent a * Q)) G →
      0 < R → R ^ 2 = squaredLength a * Q + 1 / π →
      (2 * n * r 0 / (-deriv r 1) - D / Q) * R ^ 4 * Real.exp (-2 * exponent a * Q) ≤
        energy (Q ^ 2) (width κ Q) R G := by
  let μ := squaredLength a
  have hμ := length_pos ha h0
  have hd' := neg_pos.mpr hd
  have ha0 : 0 < r 0 := by simpa only [hrad, norm_zero] using origin_pos ha h0
  let A := -deriv r 1 / 2
  let c := 2 * n * r 0 / (-deriv r 1)
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hxy : c * (A / π) = n * r 0 * (1 / π) := by
    unfold c A
    field_simp [hd.ne]
    ring
  obtain ⟨K,hK,ht⟩ := SlopeTaylor.upper (SlopeTaylor.radial hrad) h1 hd
  obtain ⟨M,hM,hm⟩ := SlopeMultiplier.upper hA.le hK hμ hκ ht
  obtain ⟨L,hL,hsh⟩ := Chapter20Shell.lemma_20_10 ha h0 har hsign hrad hκ hr
    (by positivity : 0 < 1 / π)
  have hq := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨(L + c * M) / (A / π), by positivity, ?_⟩
  intro C hC p
  filter_upwards [hsh C hC p, hq.eventually hm,
    hq.eventually (small_errors n p C (exponent_pos ha h0) hκ hr)] with d hs hu h
  intro G R Q hg hR he
  have hQ : 0 < Q := zero_lt_one.trans_le h.1
  have ht' := hu R
  rw [← width_sq κ hQ.le] at ht'
  have hu' := SlopeIntegral.mass_le r hrad ha (S := width κ Q)
    (by positivity) hR hg h.2.2.1
    (C := Real.exp (π * μ * Q) / R ^ 6 * (A / π + M / Q)) (by positivity)
    (fun s hlow hhigh => ht' s hR he hlow hhigh)
  have hb : -2 * exponent a * Q = -(π * μ * Q) := by
    rw [exponent_eq]; unfold μ; ring
  rw [hb]
  exact divide (by positivity) hc hxy hL hM hQ hR ((hs G R hg hR he).trans hu')

end
end SedenionicHopf.Chapter20SlopeEnergy
