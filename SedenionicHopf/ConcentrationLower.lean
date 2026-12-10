import SedenionicHopf.ConcentrationAlgebra
import SedenionicHopf.ConcentrationIntegral
import SedenionicHopf.ConcentrationMultiplier
import SedenionicHopf.Chapter20SlopeEnergy

/-!
# The mass and the truncated second moment

Retain the loss away from the maximum of the multiplier in Lemma
20.10. An upper bound on total mass then controls both the deficit
of that mass and the energy outside every open frequency band.
-/

namespace SedenionicHopf.ConcentrationLower

open Filter MeasureTheory EuclideanWirtinger FourierPositive FourierTestMargin
  ExponentialAbsorption ShellScales WindowDecay BargmannInput SlopeIntegral
  ConcentrationDensity
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
  {r : ℝ → ℝ} {κ : ℝ}

theorem rigid (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (G : Source n → Source d) (R δ : ℝ), let Q := dimensionScale n d
      let T := Q ^ 2
      let S := width κ Q
      let μ := squaredLength a
      let E := π * μ * Real.sqrt (2 * n * r 0 / (-deriv r 1)) * Q * Real.exp (-exponent a * Q)
      Good T (C * Q ^ p * Real.exp (-exponent a * Q)) G →
      0 < R → R ^ 2 = μ * Q + 1 / π → 0 ≤ δ → δ ≤ 1 →
      π ^ 2 / E ^ 2 * energy T S R G ≤ 1 + D * (δ + Q⁻¹) →
      |total T S R E G - 1| + defect T S R E (μ * Q) G ≤ J * (δ + Q⁻¹) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        |band T S R E (μ * Q) η G - 1| ≤ J * (δ + Q⁻¹) / η ^ 2 := by
  let A := -deriv r 1 / 2
  let K := 2 * n * r 0 / (-deriv r 1)
  let x := n * r 0 * (1 / π)
  have hr0 : 0 < r 0 := by simpa only [hrad, norm_zero] using origin_pos ha h0
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hμ := length_pos ha h0
  have hA : 0 < A := div_pos (neg_pos.mpr hd) (by norm_num)
  have hK : 0 < K := div_pos (by positivity) (neg_pos.mpr hd)
  have hx : 0 < x := by unfold x; positivity
  have he : K * (A / π) = x := by
    unfold K A x
    field_simp [hd.ne]
    ring
  obtain ⟨k,hk,ht⟩ := SlopeTaylor.upper (SlopeTaylor.radial hrad) h1 hd
  obtain ⟨c,M,hc,hcA,hM,hm⟩ := ConcentrationMultiplier.upper hA hk hμ hκ ht
  obtain ⟨L,hL,hsh⟩ := Chapter20Shell.lemma_20_10 ha h0 har hsign hrad hκ hr
    (by positivity : 0 < 1 / π)
  have hq := tendsto_dimensionScale n hn
  refine ⟨D + (L / K + M * (1 + 2 * D)) / (A / π) +
    (L / K + M * (1 + 2 * D) + A / π * D) / c, by positivity, ?_⟩
  filter_upwards [hsh C hC p, hq.eventually hm, hq.eventually (eventually_ge_atTop (L / x)),
    hq.eventually (small_errors n p C (exponent_pos ha h0) hκ hr)] with d hs hm' hL' h
  intro G R δ Q T S μ E hg hR hR' hδ hδ' hu
  have hQ : 0 < Q := zero_lt_one.trans_le h.1
  have hT : 0 < T := pow_pos hQ _
  have hE : 0 < E := by change 0 < π * squaredLength a * Real.sqrt K * Q * _; positivity
  have hxp : 0 ≤ x - L / Q := sub_nonneg.mpr ((div_le_iff₀ hQ).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hx).mp hL'))
  have ht' := hm' R
  rw [← width_sq κ hQ.le] at ht'
  have hi := ConcentrationIntegral.compare r hrad ha (S := S) (z := μ * Q)
    hT hR hE hg h.2.2.1 hc.le (H := A / π + M / Q) (hcA.trans (le_add_of_nonneg_right
      (by positivity))) (F := Real.exp (π * μ * Q) / R ^ 6) (by positivity)
    (fun s hlow hhigh => ht' s hR hR' hlow hhigh)
  have hl := ConcentrationAlgebra.normalize hμ hQ hK hR' (exponent_eq a) hxp
    ((hs G R hg hR hR').trans hi)
  have hlow : A / π - L / K / Q ≤ (A / π + M / Q) * total T S R E G -
      c * defect T S R E (μ * Q) G := by
    apply le_of_mul_le_mul_left _ hK
    rw [mul_sub, he, ← mul_div_assoc, mul_div_cancel₀ _ hK.ne']
    exact hl
  have hmass : total T S R E G ≤ 1 + D * (δ + Q⁻¹) := by rw [total_eq]; exact hu
  have hb := ConcentrationAlgebra.combine (by positivity) hc (div_nonneg hL hK.le)
    hM hD h.1 hδ hδ' (defect_nonneg _ _ _ _ _ _) hmass hlow
  refine ⟨hb,fun η hη hη' => ?_⟩
  exact (band_error hη hη' (ConcentrationDensity.integrable hT hg h.2.2.1)).trans
    (div_le_div_of_nonneg_right hb (sq_nonneg _))

end
end SedenionicHopf.ConcentrationLower
