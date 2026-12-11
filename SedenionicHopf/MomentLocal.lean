import SedenionicHopf.MomentCenter
import SedenionicHopf.MomentWindow
import SedenionicHopf.MomentTransfer

/-!
# Local planar lower bounds for every real exponent in [1,2]
-/

namespace SedenionicHopf.MomentLocal

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay BargmannInput
  ProjectiveHolomorphic ProjectiveMetric ProjectiveTranslation Chapter20WindowLift
  UniformProjectiveChart GaussianWindowCenter GaussianWindowNorms FourierPositive
  FourierTestMargin ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {a : SchwartzMap (Source 1) ℂ} {κ : ℝ}

private theorem normalize {A D w u x y v : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hu : 0 ≤ u) (hv : 1 ≤ v) (hb : w ≤ A * x + D * u) (hx : x ≤ 4 * v * y) :
    w / v ≤ A * 4 * y + D * u := by
  rw [div_le_iff₀ (zero_lt_one.trans_le hv),add_mul]
  exact hb.trans (add_le_add ((mul_le_mul_of_nonneg_left hx ha).trans_eq (by ring))
    (le_mul_of_one_le_right (mul_nonneg hd hu) hv))

/-- The radius and constant are independent of the local representative. -/
theorem lower {p : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ 2)
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ MomentPower.loss p) * Real.exp (-exponent a * Q)
      ∀ f : Source 1 → Projectivization ℂ (Source d),
        (∀ y ∈ ball (0 : Source 1) (Q^3), HasHolomorphicLiftAt f y) →
        IntegrableOn (fun x => |projectiveDeficit f x| ^ p) (ball 0 (Q^3)) →
        δ ≤ MomentCenter.mean p f (Q^3) := by
  have hB := exponent_pos ha h0
  have hμ := length_pos ha h0
  obtain ⟨C,hC,hcenter⟩ := MomentCenter.centered hB h1
  obtain ⟨A,hA,hwin⟩ := MomentWindow.uniform h1 h2 1 hB hκ hr
    (by positivity : 0 ≤ squaredLength a + 1)
  obtain ⟨D,hD,hw⟩ := hwin C hC.le 14
  obtain ⟨c,hc,hsh⟩ := MeanShell.dimension ha h0 har hsign hκ hr
  have hm := hsh C hC.le 14
  simp only [ExponentialAbsorption.dimensionScale,Nat.cast_one,div_one,Real.rpow_one,pow_one] at hm
  obtain ⟨b,hb,hsum⟩ := MomentTransfer.summed h1 h2 hB hκ hμ (exponent_eq a) hc C
  obtain ⟨hl₁,hl₂,_⟩ := MomentPower.bounds h1 h2
  obtain ⟨c',hc',hle,hscale⟩ := MomentSumScale.lower hκ hμ (exponent_eq a) hb
    (by positivity : 0 ≤ A*4) hl₁ hl₂ D
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ Q : ℝ in atTop, 2 ≤ width κ Q :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)
  refine ⟨c',hc',?_⟩
  filter_upwards [ht.eventually hcenter,hm,ht.eventually hsum,ht.eventually hscale,
    ht.eventually (hw 2),ht.eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (eventually_ge_atTop (Real.exp 1)),ht.eventually hlarge]
    with d hz hmass hs hsc hw' hQ he hS
  intro Q δ f hf hi
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hsmall : MomentCenter.mean p f (Q^3) ≤ Q^2 * Real.exp (-exponent a * Q)
  · obtain ⟨z,G,hg,hrep,hint,havg⟩ := hz f (show 0 < width κ Q by linarith) hf hi hsmall
    let R := Real.sqrt (squaredLength a * Q + 1)
    have hR : 0 < R := by unfold R; positivity
    have hr' : R^2 = squaredLength a * Q + 1 := Real.sq_sqrt (by positivity)
    have hrad : 1 ≤ R := le_of_sq_le_sq (by linarith only [hr',mul_pos hμ hp]) hR.le
    obtain ⟨Φ,hΦ,hhat,hbound,hpos⟩ := hw' G (fun y => f (z+y)) R hg hrep hint hrad
      (by linarith only [hr',hQ])
    have hmem : MemLp Φ (ENNReal.ofReal p) volume :=
      ⟨hΦ.aestronglyMeasurable,lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
    have hn := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hpos)
    have hv : 1 ≤ width κ Q ^ 2 / 2 := by nlinarith
    refine hsc _ _ (MomentCenter.nonneg p f (Q^3))
      (hs hg hΦ hhat hmem (hmass G R hg hR hr')) ?_
    exact normalize hA hD (by positivity) (Real.one_le_rpow hv (by positivity)) hn havg
  · have hl := (MomentSumScale.log_bounds hl₁ hl₂ hQ he).1
    refine le_trans ?_ (le_of_not_ge hsmall)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_left (div_nonneg hp.le (zero_le_one.trans hl)) hle).trans
      ((div_le_self hp.le hl).trans ?_)
    exact le_self_pow₀ hQ (by decide)

end
end SedenionicHopf.MomentLocal
