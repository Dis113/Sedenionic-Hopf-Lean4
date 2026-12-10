import SedenionicHopf.Chapter20LocalSlope

/-!
# Upper bound on total spectral mass in Corollary 20.12

Use the window at the Gaussian center from Theorem 20.11. The
coefficient of the normalized mass tends to one uniformly in the
choice of the map as the excess error and the inverse scale vanish.
-/

namespace SedenionicHopf.ConcentrationUpper

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput Chapter20WindowLift SlopeIntegral
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem square {P Q δ : ℝ} (hP : 0 ≤ P) (hQ : 1 ≤ Q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (1 + δ + P / Q) ^ 2 ≤ 1 + (3 + P) * (1 + P) * (δ + Q⁻¹) := by
  have hp := zero_lt_one.trans_le hQ
  have h₁ : 2 + (δ + P / Q) ≤ 3 + P := by linarith [div_le_self hP hQ]
  have h₂ : δ + P / Q ≤ (1 + P) * (δ + Q⁻¹) := by
    rw [div_eq_mul_inv]
    linarith [mul_nonneg hP hδ, show 0 ≤ Q⁻¹ by positivity]
  calc
    _ = 1 + (2 + (δ + P / Q)) * (δ + P / Q) := by ring
    _ ≤ _ := by rw [mul_assoc (3 + P)]; gcongr

/-- The same linear loss works throughout the full range 0 ≤ δ ≤ 1.
Here A is the leading coefficient of the reference quadratic error. -/
theorem normalized {A L H K : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Q δ E X M V B : ℝ,
      let star := A * Q * Real.exp (-B * Q)
      1 ≤ Q → 0 ≤ δ → δ ≤ 1 → 0 ≤ E → E ≤ (1 + δ) * star → 0 ≤ X → 0 < V →
      M ≤ (1 + H / Q) * V * E ^ 2 →
      π * Real.sqrt V * Real.sqrt X ≤ (1 + L / (Q * Real.sqrt Q)) * Real.sqrt M +
        K * Real.sqrt V * Q⁻¹ * Real.exp (-B * Q) →
      π ^ 2 / star ^ 2 * X ≤ 1 + D * (δ + Q⁻¹) := by
  let J := L + H + L * H
  let P := 2 * J + K / A
  have hJ : 0 ≤ J := by unfold J; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨(3 + P) * (1 + P), by positivity, ?_⟩
  intro Q δ E X M V B star hQ hδ hδ' hE hE' hX hV hm hw
  have hp := zero_lt_one.trans_le hQ
  have hs : 0 < star := by unfold star; positivity
  have hk : K * Q⁻¹ * Real.exp (-B * Q) ≤ K / A / Q * star := by
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ hQ))
      (Real.exp_pos _).le).trans_eq ?_
    unfold star
    field_simp; ring
  have ht : π * Real.sqrt X ≤ (1 + δ + P / Q) * star := by
    refine (WindowSlopeAlgebra.metric hL hH hQ hE hV hm hw).trans ?_
    calc
      _ ≤ (1 + J / Q) * ((1 + δ) * star) + K / A / Q * star :=
        add_le_add (mul_le_mul_of_nonneg_left hE' (show 0 ≤ 1 + J / Q by positivity)) hk
      _ = (1 + δ + (J * (1 + δ) + K / A) / Q) * star := by ring
      _ ≤ _ := by
        have hj : J * (1 + δ) + K / A ≤ P := by
          unfold P
          exact add_le_add (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith) hJ) le_rfl
        gcongr
  refine le_trans ?_ (square hP hQ hδ hδ')
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < star ^ 2)]
  have ht' := pow_le_pow_left₀ (by positivity) ht 2
  rwa [mul_pow, Real.sq_sqrt hX, mul_pow] at ht'

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {r : ℝ → ℝ} {κ : ℝ}

/-- A near optimizer admits one center and an actual lift with
controlled potential and an upper bound on the normalized mass.
The constants and dimension threshold are uniform in the excess δ. -/
theorem centered (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (f : Source n → Projectivization ℂ (Source d)) (δ : ℝ),
      let Q := dimensionScale n d
      let T := Q ^ 2
      let U := ball (0 : Source n) (Q ^ 3)
      let E := Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U)
      let S := width κ Q
      let R := Real.sqrt (squaredLength a * Q + 1 / π)
      let B := exponent a
      let star := π * squaredLength a * Real.sqrt (2 * n * r 0 / (-deriv r 1)) *
        Q * Real.exp (-B * Q)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      0 ≤ δ → δ ≤ 1 → E ≤ (1 + δ) * star →
      ∃ c : Source n, Window (hs f) 2 Q S c ∧
        ∃ G : Source n → Source d, ∃ hg : Good T
            (C * Q ^ (1 + 2 * n + 6 * n + 4) * Real.exp (-B * Q)) G,
          (∀ y (hy : y ∈ ball (0 : Source n) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f (c + y)) ∧
          π ^ 2 / star ^ 2 * energy T S R G ≤ 1 + D * (δ + Q⁻¹) := by
  let A := π * squaredLength a * Real.sqrt (2 * n * r 0 / (-deriv r 1))
  have hμ := length_pos ha h0
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hr0 : 0 < r 0 := by simpa only [hrad, norm_zero] using origin_pos ha h0
  have hc : 0 < 2 * n * r 0 / (-deriv r 1) := div_pos (by positivity) (neg_pos.mpr hd)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨_,_,hcenter⟩ := Chapter20CenteredEnergy.centered ha h0 har hsign hrad h1 hd hκ hr
  obtain ⟨C,hC,hcen⟩ := hcenter (2 * A)
  obtain ⟨L,K,hL,hK,hw⟩ := Chapter20WindowDerivative.windowder33 n (exponent_pos ha h0)
    hκ hr hμ (show 0 ≤ 1 / π by positivity) C hC.le (1 + 2 * n + 6 * n + 4)
  obtain ⟨D,hD,hu⟩ := normalized hA hL
    (show 0 ≤ 80 * n * Real.sqrt (n : ℝ) by positivity) hK
  refine ⟨C,D,hC,hD,?_⟩
  have hq := tendsto_dimensionScale n hn
  filter_upwards [hcen 0, hq.eventually hw, hq.eventually (width_large hκ),
    hq.eventually (eventually_ge_atTop 1)] with d hcen' hder hwid hQ
  intro f δ Q T U E S R B star hf hi hδ hδ' hE
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hs : 0 ≤ star := by unfold star; positivity
  have hm : E ≤ 2 * A * Q * Real.exp (-B * Q) :=
    hE.trans ((mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hs).trans_eq
      (by unfold star A; ring))
  obtain ⟨z,hz,hw',G,hg,hrep,_,_⟩ := hcen' f hf hi hm
  have hR : R ^ 2 = squaredLength a * Q + 1 / π := Real.sq_sqrt (by positivity)
  obtain ⟨hint,heq⟩ := Chapter20LocalSlope.translated hf hz
  have hbound := hder G (fun y => f (z + y)) R hg hrep hint hR
  have hS : 0 < S := zero_lt_one.trans_le hwid
  exact ⟨z,hz,G,hg,hrep,hu Q δ E _ _ _ B hQ hδ hδ' (Real.sqrt_nonneg _) hE
    (energy_nonneg _ _ _ _) (by positivity) (heq.le.trans hw') hbound⟩

end
end SedenionicHopf.ConcentrationUpper
