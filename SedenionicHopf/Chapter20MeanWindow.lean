import SedenionicHopf.MeanIteration
import SedenionicHopf.MeanRemainder

/-!
# Equation smoothL133 of Theorem 20.13

The Fourier transform is specified pointwise on the full frequency space.
The coefficient of the weighted deficit is independent of the order j,
the polynomial loss of the lift, the radius and the target dimension.
Only the threshold needs to grow with the order.
-/

namespace SedenionicHopf.Chapter20MeanWindow

open Filter MeasureTheory Metric EuclideanWirtinger GaussianWindowNorms WindowDecay
  ProjectiveMetric UniformProjectiveChart BargmannInput Chapter20Localization
  MeanNorm MeanMultiplier MeanIteration MeanRemainder
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem combine {M L Q P Z A D Y : ℝ} (hQ : 1 ≤ Q) (hL : L ≤ Q)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (h : Z ≤ D * Y) (he : M + L / Q * (M + Z) + A * Y = P) :
    P ≤ 2 * M + (D + A) * Y := by
  have hr := (div_le_one (zero_lt_one.trans_le hQ)).mpr hL
  have hb := mul_le_of_le_one_left (add_nonneg hM hZ) hr
  linarith

/-- The absolute-deficit version works for every local representative
with the stated potential estimate. R can vary throughout [1, √(HQ)]. -/
theorem uniform (n : ℕ) [NeZero n] {B κ H : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ j : ℕ, ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (G : Source n → Source d)
      (f : Source n → Projectivization ℂ (Source d)) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      ∀ hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
      IntegrableOn (fun x => W S x * |projectiveDeficit f x|) (ball 0 T) →
      1 ≤ R → R ^ 2 ≤ H * Q →
      Bound (spectrum T S R G) (A * mass T S f + D * ((Q⁻¹) ^ j * Real.exp (-B * Q))) := by
  obtain ⟨K,hK,hk⟩ := MeanMultiplier.uniform n
  refine ⟨2 * K * π * n,by positivity,fun C hC p =>
    ⟨H * K * C * (κ ^ 2) ^ n + H * K, by positivity, fun j => ?_⟩⟩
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
  have hi' := MeanIteration.iterate (κ := κ) (G := G) (f := f) m hQ hR hs
    (by positivity : 0 ≤ C * Q ^ p * Real.exp (-B * Q)) hK hkr hc.le (hd Q hQ) hg hrep hi
  have hb := MeanRemainder.replace hp hs hkr hK hRQ hg hε (hl G hg) hi'
  have hz := MeanRemainder.terminal (n := n) (κ := κ) (p := p) (j := j) hp hK hC
    (Real.exp_pos (-B * Q)).le hRQ
  have hm := mass_nonneg T S f
  refine MeanAlgebra.weaken hb ?_
  rw [show 2 * K * π * n * mass T S f = 2 * (K * (π * n * mass T S f)) by ring]
  exact combine hQ hL (by positivity) (by positivity) hz rfl

/-- The estimate for a contractive map at the radius R² = μQ + 1.
The two constants work simultaneously for all polynomial savings. -/
theorem smoothL133 (n : ℕ) [NeZero n] {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hr : B < π / (32 * κ ^ 2)) (hμ : 0 < μ) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ j : ℕ, ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} (G : Source n → Source d) (f : Source n → Projectivization ℂ (Source d)) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      ∀ hg : Good T (C * Q ^ p * Real.exp (-B * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
      (∀ y ∈ ball (0 : Source n) T, HasContractiveMetricAt f y) →
      IntegrableOn (fun y => W S y * projectiveDeficit f y) (ball 0 T) →
      0 < R → R ^ 2 = μ * Q + 1 →
      ∃ Φ : Source n → ℂ, Integrable Φ ∧ 𝓕 Φ = spectrum T S R G ∧
        (∫ y, ‖Φ y‖) ≤ A * (∫ y in ball (0 : Source n) T, W S y * projectiveDeficit f y) +
          D * ((Q⁻¹) ^ j * Real.exp (-B * Q)) := by
  obtain ⟨A,hA,ha⟩ := uniform n hB hκ hr (by positivity : 0 ≤ μ + 1)
  obtain ⟨D,hD,hd⟩ := ha C hC p
  refine ⟨A,D,hA,hD,fun j => ?_⟩
  filter_upwards [hd j, eventually_ge_atTop (1 : ℝ)] with Q h hQ
  intro d G f R T S hg hrep hf hi hR he
  have eq : (fun y => W S y * projectiveDeficit f y) =ᵐ[volume.restrict (ball 0 T)]
      (fun y => W S y * |projectiveDeficit f y|) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [abs_of_nonneg (projectiveDeficit_nonneg (hf y hy))]
  rw [integral_congr_ae eq]
  exact h G f R hg hrep (hi.congr_fun_ae eq) (by nlinarith) (by nlinarith)

end
end SedenionicHopf.Chapter20MeanWindow
