import SedenionicHopf.WindowDecay
import SedenionicHopf.BargmannEntire
import SedenionicHopf.Chapter20WindowLift

/-!
# From the metric hypothesis on the large ball to equation linear33

The same center, local representative and entire integral serve throughout.
The estimate for every prescribed order holds for all admissible lifts.
Thus neither the choice of center nor that of lift needs to depend on the
order of the desired polynomial saving.
-/

namespace SedenionicHopf.Chapter20Localization

open Metric Filter MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy Chapter20LocalReduction GaussianWindowCenter GaussianWindowNorms
  ControlledHolomorphicGauge GaussianCutoff BargmannInput BargmannEntire
  BargmannLinearization GaussianCorrelationConsequences WindowDecay Chapter20WindowLift
  ExponentialAbsorption
open scoped Real ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {B κ : ℝ}

/-- The norm estimates refer to the same explicitly defined remainder. -/
def Linearized (Q S B : ℝ) (j : ℕ) (G : Source n → Source d) : Prop :=
  let T := Q ^ 2
  let e := remainder T S G
  (∀ x, traceDensity T S G x = W S x + W S x * (theta T x * potentialError G x) + e x) ∧
  Integrable e ∧ Integrable (fun x => e x ^ 2) ∧
  Q ^ j * (∫ x, |e x|) ≤ Real.exp (-B * Q) ∧
  Q ^ j * Real.sqrt (∫ x, e x ^ 2) ≤ Real.exp (-B * Q)

/-- Uniform, prior to choosing any projective representative. -/
theorem linear33 (n : ℕ) [NeZero n] (C : ℝ) (p j : ℕ)
    (hB : 0 < B) (hκ : 0 < κ) (hr : B < π / (32 * κ ^ 2)) :
    ∀ᶠ Q : ℝ in atTop, 1 ≤ Q ∧ 1 ≤ width κ Q ∧ C * Q ^ p * Real.exp (-B * Q) ≤ 1 ∧
      ∀ {d : ℕ} (G : Source n → Source d), Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
        Linearized Q (width κ Q) B j G := by
  filter_upwards [negligible n p j C hB hκ hr] with Q h
  obtain ⟨hQ,hS,hε,he⟩ := h
  have hq := zero_lt_one.trans_le hQ
  have hs := zero_lt_one.trans_le hS
  refine ⟨hQ,hS,hε,?_⟩
  intro d G hg
  obtain ⟨hi,hi',h1,h2⟩ := linearize hs (by positivity) hg hε
  have hs' : width κ Q ≤ 2 * width κ Q ^ 2 := by nlinarith
  refine ⟨fun x => ?_,hi,hi',?_,?_⟩
  · unfold remainder
    ring
  · exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq.le _)).trans he
  · exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le hs' n) (errorBound_nonneg _ _ _ _))) (pow_nonneg hq.le _)).trans he

/-- All conclusions concern the same G and the actual field of 20.9. -/
def Localized (f : Source n → Projectivization ℂ (Source d))
    (Q S B C : ℝ) (k j : ℕ) : Prop :=
  let T := Q ^ 2
  let lam := 1 + (S ^ 2)⁻¹
  let ε := C * Q ^ (k + 6 * n + 4) * Real.exp (-B * Q)
  (∀ x ∈ ball (0 : Source n) T, hs f x ≤ C * Q ^ (k + 6 * n) * Real.exp (-B * Q)) ∧
  ∃ G : Source n → Source d, ∃ hg : Good T ε G,
    (∀ x (hx : x ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G x) (hg.2.1 x hx) = f x) ∧
    (∀ w ∈ ball (0 : Source n) T, weightedNorm G w ≤ 2) ∧
    (∀ i, Integrable (fun w => G w i) (BargmannLift.ballMeasure T)) ∧
    Differentiable ℂ (extension T G) ∧
    (∀ x, weightedNorm (extension T G) x ≤ 2 ^ n * 2) ∧
    (∀ x ∈ ball (0 : Source n) (T / 2),
      ‖extension T G x - G x‖ * Real.exp (-π * ‖x‖ ^ 2 / 2) ≤
        2 * 4 ^ n * 2 * Real.exp (-π * T ^ 2 / 16)) ∧
    (∀ x, 0 ≤ traceDensity T S G x ∧ traceDensity T S G x ≤ (2 ^ n * 2) ^ 2 * W S x) ∧
    ContDiff ℝ ∞ (fun x => theta T x * potentialError G x) ∧
    HasCompactSupport (fun x => theta T x * potentialError G x) ∧
    Linearized Q S B j G ∧
    (∫ ξ, ‖deconvolved lam (field T G) ξ‖ ^ 2) ≤
      (4 * lam ^ 3) ^ n * 2 ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2

theorem of_controlled (n : ℕ) [NeZero n] (C : ℝ) (k j : ℕ)
    (hB : 0 < B) (hκ : 0 < κ) (hr : B < π / (32 * κ ^ 2)) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)),
      Controlled f Q B C k → Localized f Q (width κ Q) B C k j := by
  filter_upwards [linear33 n C (k + 6 * n + 4) j hB hκ hr] with Q h
  obtain ⟨hQ,hS,hε,hl⟩ := h
  have hq := zero_lt_one.trans_le hQ
  have hT : 0 < Q ^ 2 := by positivity
  intro d f h
  obtain ⟨⟨G,hG,h0,hrep,hv⟩,hm⟩ := h
  have hg : Good (Q ^ 2) (C * Q ^ (k + 6 * n + 4) * Real.exp (-B * Q)) G := ⟨hG,h0,hv⟩
  have hi := BargmannInput.integrable hg hε
  exact ⟨hm,G,hg,hrep,fun _ hx => weighted_le hg hε hx,hi,entire hi,
    weighted_extension hg hε,fun _ hx => BargmannApproximation.approximation hT hG hi
      (by norm_num : (0 : ℝ) ≤ 2) (fun _ hw => weighted_le hg hε hw) hx,
    density_bounds hg hε _,smooth_mul hT (BargmannInput.smooth hg),compact_mul hT _,
    hl G hg,spectral_bound hT hg hε hS⟩

/-- Centering on the original ball, followed by the full extension and
linearization. The target dimension is independent of the real scale. -/
theorem uniform (n : ℕ) [NeZero n] (A : ℝ)
    (hB : 0 < B) (hκ : 0 < κ) (hr : B < π / (32 * κ ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k j : ℕ, ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)) {h : Source n → ℝ} {p : ℝ},
      let U := ball (0 : Source n) (Q ^ 3)
      1 ≤ p → (∀ z ∈ U, HasHolomorphicLiftAt f z) → Input f U h p →
      IntegrableOn (fun z => h z ^ p) U → pMean h p (Q ^ 3) ≤ A * Q ^ k * Real.exp (-B * Q) →
      ∃ c, Window h p Q (width κ Q) c ∧
        Localized (fun y => f (c + y)) Q (width κ Q) B C (k + 2 * n) j := by
  obtain ⟨C,hC,hw⟩ := Chapter20WindowLift.uniform n A hB
  refine ⟨C,hC,fun k j => ?_⟩
  filter_upwards [width_large hκ,hw k,of_controlled n C (k + 2 * n) j hB hκ hr] with Q hS h h'
  intro d f g p U hp hf hin hi hm
  obtain ⟨c,hc,hf'⟩ := h f (zero_lt_one.trans_le hS) hp hf hin hi hm
  exact ⟨c,hc,h' _ hf'⟩

/-- The scale Q = d^(1/n) and the rate condition used in the manuscript. -/
theorem localization (n : ℕ) [NeZero n] (A : ℝ)
    (hB : 0 < B) (hκ : 0 < κ) (hr : 2 * B + 1 < π / (16 * κ ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k j : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ (f : Source n → Projectivization ℂ (Source d)) {h : Source n → ℝ} {p : ℝ},
      let Q := dimensionScale n d
      let U := ball (0 : Source n) (Q ^ 3)
      1 ≤ p → (∀ z ∈ U, HasHolomorphicLiftAt f z) → Input f U h p →
      IntegrableOn (fun z => h z ^ p) U → pMean h p (Q ^ 3) ≤ A * Q ^ k * Real.exp (-B * Q) →
      ∃ c, Window h p Q (width κ Q) c ∧
        Localized (fun y => f (c + y)) Q (width κ Q) B C (k + 2 * n) j := by
  obtain ⟨C,hC,h⟩ := uniform n A hB hκ (rate_of_window hκ hr)
  refine ⟨C,hC,fun k j => ?_⟩
  filter_upwards [(tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))).eventually
    (h k j)] with d hd
  exact fun f => hd f

end
end SedenionicHopf.Chapter20Localization
