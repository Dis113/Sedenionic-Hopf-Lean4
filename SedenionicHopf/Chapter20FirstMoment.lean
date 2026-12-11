import SedenionicHopf.Chapter20MeanWindow
import SedenionicHopf.MeanShell
import SedenionicHopf.MeanCenter

/-!
# The two estimates on a common lift in Theorem 20.13

Choose the center by the first moment of the original contractive map.
The lift on this translated ball supplies both the physical L¹ estimate
and the lower bound for the deconvolved spectral moment at offset one.
No symmetry of the Fourier test is assumed.
-/

namespace SedenionicHopf.Chapter20FirstMoment

open Filter MeasureTheory Metric EuclideanWirtinger UniformProjectiveChart
  Chapter20MeanDeficit FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput MeanRemainder
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {κ : ℝ}

/-- The center, the lift, and the two estimates for the same spectrum.
The constants are fixed before the polynomial saving j. -/
theorem centered (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ C A D c : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ D ∧ 0 < c ∧
    ∀ j : ℕ, ∀ᶠ d : ℕ in atTop, ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let S := width κ Q
      let T := Q ^ 2
      let E := Real.exp (-exponent a * Q)
      let V := (S ^ 2 / 2) ^ n
      let R := Real.sqrt (squaredLength a * Q + 1)
      (∀ z ∈ ball (0 : Source n) (Q ^ 3), HasContractiveMetricAt f z) →
      meanDeficit f (Q ^ 3) ≤ Q ^ (3 / 2 - (n : ℝ)) * E →
      ∃ (z : Source n) (G : Source n → Source d),
        ∃ hg : Good T (C * Q ^ (2 + 2 * n + 6 * n + 4) * E) G,
          (∀ y (hy : y ∈ ball (0 : Source n) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f (z + y)) ∧
          c * V ≤ MeanShell.mass T S R G ∧
          ∃ Φ : Source n → ℂ, Integrable Φ ∧ 𝓕 Φ = spectrum T S R G ∧
            (∫ y, ‖Φ y‖) ≤ A * V * meanDeficit f (Q ^ 3) + D * ((Q⁻¹) ^ j * E) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  let p := 2 + 2 * n + 6 * n + 4
  obtain ⟨C,hC,hcenter⟩ := MeanCenter.centered n hB
  obtain ⟨A,D,hA,hD,hwin⟩ := Chapter20MeanWindow.smoothL133 n hB hκ hr hμ C hC.le p
  obtain ⟨c,hc,hsh⟩ := MeanShell.dimension ha h0 har hsign hκ hr
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨C,A * (2 * 2 ^ n),D,c,hC,by positivity,hD,hc,fun j => ?_⟩
  filter_upwards [ht.eventually hcenter, ht.eventually (hwin j), hsh C hC.le p,
    ht.eventually (eventually_ge_atTop (1 : ℝ)), ht.eventually (width_large hκ)]
    with d hce hw hs hQ hS
  intro f Q S T E V R hf hm
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hsp : 0 < S := zero_lt_one.trans_le hS
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ^ 2 = squaredLength a * Q + 1 := Real.sq_sqrt (by positivity)
  have hm' := hm.trans (mul_le_mul_of_nonneg_right (MeanCenter.scale_le n hQ)
    (show 0 ≤ E from (Real.exp_pos _).le))
  obtain ⟨z,G,hg,hrep,hf',hi,havg⟩ := hce f hsp hf hm'
  obtain ⟨Φ,hΦ,hhat,hbound⟩ := hw G (fun y => f (z+y)) R hg hrep hf' hi hR hR'
  refine ⟨z,G,hg,hrep,hs G R hg hR hR',Φ,hΦ,hhat,hbound.trans (add_le_add ?_ le_rfl)⟩
  refine (mul_le_mul_of_nonneg_left havg hA).trans_eq ?_
  have hv : 2 ^ n * V = (S ^ 2) ^ n := by unfold V; rw [← mul_pow]; congr 1; ring
  rw [← hv]
  ring

end
end SedenionicHopf.Chapter20FirstMoment
