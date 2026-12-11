import SedenionicHopf.MomentRemainder
import SedenionicHopf.Chapter20MeanWindow

/-!
# Uniform smoothing for the planar error moments

The constants are independent of the polynomial order of the savings.
-/

namespace SedenionicHopf.MomentWindow

open Filter MeasureTheory Metric EuclideanWirtinger GaussianWindowNorms WindowDecay
  ProjectiveMetric UniformProjectiveChart BargmannInput Chapter20Localization
  MomentAlgebra MeanMultiplier MomentPhysical MeanRemainder
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private Chapter20MeanWindow.combine from SedenionicHopf.Chapter20MeanWindow

theorem uniform {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) (n : ℕ) [NeZero n] {B κ H : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ j : ℕ, ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (G : Source n → Source d)
      (f : Source n → Projectivization ℂ (Source d)) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      ∀ hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
      IntegrableOn (fun x => W S x ^ q * |projectiveDeficit f x| ^ q) (ball 0 T) →
      1 ≤ R → R ^ 2 ≤ H * Q →
      Bound q (MeanRemainder.spectrum T S R G) (A * mass q T S f + D * ((Q⁻¹) ^ j * Real.exp (-B * Q))) := by
  obtain ⟨K,hK,hk⟩ := MeanMultiplier.uniform n
  refine ⟨2 * K * π * n,by positivity,fun C hC p =>
    ⟨H * K * C * (κ ^ 2) ^ n + H * K * 2, by positivity, fun j => ?_⟩⟩
  let m := 1 + p + 3 * n + j
  obtain ⟨c,hc,hd⟩ := WindowDerivatives.uniform n (2 * (m + 1)) hκ
  let F := MeanStep.factor n K
  let L := F * WindowIteration.cost c F m
  filter_upwards [linear33 n C p (j+1) hB hκ hr, eventually_ge_atTop L] with Q he hL
  intro d G f R T S hg hrep hi hR hRQ
  obtain ⟨hQ,hS,hε,hl⟩ := he
  have hp := zero_lt_one.trans_le hQ
  have hs := zero_lt_one.trans_le hS
  have hkr := hk R (zero_lt_one.trans_le hR)
  have hi' := MomentIteration.iterate (κ := κ) (G := G) (f := f) hq m hQ hR hS
    (by positivity : 0 ≤ C * Q ^ p * Real.exp (-B * Q)) hK hkr hc.le (hd Q hQ) hg hrep hi
  have hb := MomentRemainder.replace hq hq' hp hs hkr hK hRQ hg hε (hl G hg) hi'
  have hz := MeanRemainder.terminal (n := n) (κ := κ) (p := p) (j := j) hp hK hC
    (Real.exp_pos (-B * Q)).le hRQ
  have hm := mass_nonneg q T S f
  refine MomentAlgebra.weaken hb ?_
  rw [show 2 * K * π * n * mass q T S f = 2 * (K * (π * n * mass q T S f)) by ring]
  exact Chapter20MeanWindow.combine hQ hL (by positivity) (by positivity) hz rfl

end
end SedenionicHopf.MomentWindow
