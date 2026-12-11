import SedenionicHopf.DampSumCenter
import SedenionicHopf.Chapter20DampTransfer

/-!
# The planar local bound from the absolute error estimate
-/

namespace SedenionicHopf.DampSumLocal

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay BargmannInput
  ProjectiveHolomorphic ProjectiveMetric ProjectiveTranslation Chapter20WindowLift
  UniformProjectiveChart GaussianWindowCenter GaussianWindowNorms FourierPositive
  FourierTestMargin ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {a : SchwartzMap (Source 1) ℂ} {κ : ℝ}

/-- The uniform absolute bound at the origin for finite first moments. -/
theorem lower (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (hband : ∀ C : ℝ, 0 < C → DampSum.Bands (exponent a) κ (squaredLength a) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      ∀ f : Source 1 → Projectivization ℂ (Source d),
        (∀ y ∈ ball (0 : Source 1) (Q^3), HasHolomorphicLiftAt f y) →
        IntegrableOn (fun x => |projectiveDeficit f x|) (ball 0 (Q^3)) →
        δ ≤ DampSumCenter.mean f (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨C,hC,hcenter⟩ := DampSumCenter.centered hB
  obtain ⟨A,hA,hwin⟩ := Chapter20MeanWindow.uniform 1 hB hκ hr
    (by positivity : 0 ≤ squaredLength a + 1)
  obtain ⟨D,_,hw⟩ := hwin C hC.le 14
  obtain ⟨c,hc,hsh⟩ := MeanShell.dimension ha h0 har hsign hκ hr
  have hm := hsh C hC.le 14
  simp only [ExponentialAbsorption.dimensionScale,Nat.cast_one,div_one,Real.rpow_one,pow_one] at hm
  obtain ⟨b,hb,hsum⟩ := Chapter20DampTransfer.summed hκ hμ (exponent_eq a) hc (hband C hC)
  obtain ⟨c',hc',hle,hscale⟩ := DampSumScale.lower hκ hμ (exponent_eq a) hb
    (by positivity : 0 ≤ A*4) D
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨c',hc',?_⟩
  filter_upwards [ht.eventually hcenter,hm,ht.eventually hsum,ht.eventually hscale,
    ht.eventually (hw 2),ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_ge_atTop (Real.exp 1)),ht.eventually (width_large hκ)]
    with d hz hmass hs hsc hw' hQ he hS
  intro Q δ f hf hi
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hsmall : DampSumCenter.mean f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨z,G,hg,hrep,hint,havg⟩ := hz f (zero_lt_one.trans_le hS) hf hi hsmall
    let R := Real.sqrt (squaredLength a * Q + 1)
    have hR : 0 < R := by unfold R; positivity
    have hr' : R^2 = squaredLength a * Q + 1 := Real.sq_sqrt (by positivity)
    have hrad : 1 ≤ R := le_of_sq_le_sq (by linarith only [hr',mul_pos hμ hp]) hR.le
    obtain ⟨Φ,hΦ,hhat,hbound⟩ := hw' G (fun y => f (z+y)) R hg hrep hint hrad
      (by linarith only [hr',hQ])
    refine hsc _ _ (DampSumCenter.nonneg f (Q^3))
      (hs hg hΦ hhat (hmass G R hg hR hr')) (hbound.trans (add_le_add ?_ le_rfl))
    exact (mul_le_mul_of_nonneg_left havg hA).trans_eq (by ring)
  · have hl := (DampSumScale.log_bounds hQ he).1
    refine le_trans ?_ (le_of_not_ge hsmall)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (div_nonneg hp.le (zero_le_one.trans hl)) hle).trans
      ((div_le_self hp.le hl).trans ?_)
    exact le_self_pow₀ hQ (by decide)

end
end SedenionicHopf.DampSumLocal
