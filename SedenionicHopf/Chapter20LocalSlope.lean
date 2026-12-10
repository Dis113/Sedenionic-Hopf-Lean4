import SedenionicHopf.WindowSlopeAlgebra
import SedenionicHopf.Chapter20CenteredEnergy
import SedenionicHopf.Chapter20WindowDerivative

/-!
# Local quadratic lower bound of Theorem 20.11

Choose the Gaussian scale once for the test. Apply both the spectral
and the metric bound to the same lift. The case of error already above
the leading term needs no lift.
-/

namespace SedenionicHopf.Chapter20LocalSlope

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput Chapter20WindowLift
  GaussianWindowNorms SlopeIntegral
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ} {r : ℝ → ℝ}

theorem choose_scale {B : ℝ} (hB : 0 < B) :
    ∃ κ : ℝ, 0 < κ ∧ B < π / (32 * κ ^ 2) := by
  refine ⟨Real.sqrt (π / (64 * B)),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),show π / (32 * (π / (64 * B))) = 2 * B by
    have := Real.pi_pos
    field_simp
    ring]
  linarith

/-- Pull the weighted integral back to the same translated map as the lift. -/
theorem translated {d : ℕ} {Q S : ℝ} {z : Source n}
    {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x ∈ ball (0 : Source n) (Q ^ 3), HasHolomorphicLiftAt f x)
    (hz : Window (hs f) 2 Q S z) :
    let U := ball (0 : Source n) (Q ^ 2)
    let g := fun y => f (z + y)
    IntegrableOn (fun y => W S y ^ 2 * hs g y ^ 2) U ∧
      (∫ y in U, W S y ^ 2 * hs g y ^ 2) = ∫ y in U, W S y ^ 2 * hs f (z + y) ^ 2 := by
  intro U g
  have hn : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hT : Q ^ 2 ≤ 20 * Real.sqrt (n : ℝ) * Q ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have he : Set.EqOn (fun y => W S y ^ 2 * hs f (z + y) ^ 2)
      (fun y => W S y ^ 2 * hs g y ^ 2) U := by
    intro y hy
    have hmem : z + y ∈ ball (0 : Source n) (Q ^ 3) :=
      hz.interior (by simpa [mem_closedBall,dist_eq_norm] using
        (mem_ball_zero_iff.mp hy).le.trans hT)
    simp only [g, translate_hs (hf _ hmem)]
  have hi : IntegrableOn (fun y => W S y ^ 2 * hs f (z + y) ^ 2) U := by
    simpa only [Real.rpow_two] using hz.weighted_integrable
  exact ⟨hi.congr_fun he measurableSet_ball,setIntegral_congr_fun measurableSet_ball he.symm⟩

/-- The local estimate on the original open ball with the exact
coefficient and a single error constant for all maps and dimensions. -/
theorem local_lower (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ d : ℕ in atTop,
      ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let U := ball (0 : Source n) (Q ^ 3)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      (π * squaredLength a * Real.sqrt (2 * n * r 0 / (-deriv r 1)) - F / Q) *
        Q * Real.exp (-exponent a * Q) ≤
        Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U) := by
  have hμ := length_pos ha h0
  have hB := exponent_pos ha h0
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hr0 : 0 < r 0 := by simpa only [hrad, norm_zero] using origin_pos ha h0
  have hc : 0 < 2 * n * r 0 / (-deriv r 1) :=
    div_pos (by positivity) (neg_pos.mpr hd)
  let A := π * squaredLength a * Real.sqrt (2 * n * r 0 / (-deriv r 1))
  obtain ⟨κ,hκ,hr⟩ := choose_scale hB
  obtain ⟨D,hD,hspec⟩ := Chapter20CenteredEnergy.centered ha h0 har hsign hrad h1 hd hκ hr
  obtain ⟨C,hC,hcenter⟩ := hspec A
  obtain ⟨L,K,hL,hK,hw⟩ := Chapter20WindowDerivative.windowder33 n hB hκ hr hμ
    (show 0 ≤ 1 / π by positivity) C hC.le (1 + 2 * n + 6 * n + 4)
  obtain ⟨F,hF,hcombine⟩ := WindowSlopeAlgebra.local_lower hμ hc hD hL
    (show 0 ≤ 80 * n * Real.sqrt (n : ℝ) by positivity) hK
  refine ⟨F,hF,?_⟩
  have hq := tendsto_dimensionScale n hn
  filter_upwards [hcenter 0,hq.eventually hw,hq.eventually hcombine,
    hq.eventually (width_large hκ),hq.eventually (eventually_gt_atTop 0)]
    with d hcen hder hfin hwid hQ
  intro f Q U hf hi
  let E := Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U)
  have hp : 0 < Q := hQ
  by_cases hsmall : E ≤ A * Q * Real.exp (-exponent a * Q)
  · obtain ⟨z,hz,hm,G,hg,hrep,_,hx⟩ := hcen f hf hi hsmall
    let R := Real.sqrt (squaredLength a * Q + 1 / π)
    have hR : R ^ 2 = squaredLength a * Q + 1 / π := Real.sq_sqrt (by positivity)
    obtain ⟨hint,heq⟩ := translated hf hz
    have hbound := hder G (fun y => f (z + y)) R hg hrep hint hR
    have hS : 0 < width κ Q := zero_lt_one.trans_le hwid
    exact hfin E _ _ _ R (exponent a) (Real.sqrt_nonneg _)
      (integral_nonneg fun _ => by positivity) (by positivity) hR hx (heq.le.trans hm) hbound
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self A (div_nonneg hF hp.le)) hp.le)
      (Real.exp_pos _).le).trans (le_of_not_ge hsmall)

end
end SedenionicHopf.Chapter20LocalSlope
