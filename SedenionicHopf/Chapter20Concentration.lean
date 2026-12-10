import SedenionicHopf.ConcentrationLower
import SedenionicHopf.ConcentrationUpper
import SedenionicHopf.ConcentrationBand
import SedenionicHopf.LatticeKissing

/-!
# Corollary 20.12, quantitative concentration

All widths use the same center and lift. The scale and both constants
are uniform over centers of the original ball, maps and relative errors.
-/

namespace SedenionicHopf.Chapter20Concentration

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy FourierPositive FourierTestMargin ExponentialAbsorption
  ShellScales WindowDecay BargmannInput Chapter20WindowLift ConcentrationDensity
  PolarizedMultiplier
open scoped Real FourierTransform Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {μ K : ℝ}

/-- The leading term in the quadratic error. -/
def star (μ K Q : ℝ) : ℝ := π * μ * Real.sqrt K * Q * Real.exp (-(π * μ / 2) * Q)

/-- The chosen lift represents the translated map. Its trace satisfies
equation rigid39 and the open-band bound for every width at once. -/
def concentrated (μ K κ C J δ : ℝ) (f : Source n → Projectivization ℂ (Source d))
    (c z : Source n) (G : Source n → Source d) : Prop :=
  let Q := dimensionScale n d
  let T := Q ^ 2
  let S := width κ Q
  let R := Real.sqrt (μ * Q + 1 / π)
  let E := star μ K Q
  let g := fun y => f (c + y)
  Window (hs g) 2 Q S z ∧
    ∃ hg : Good T (C * Q ^ (1 + 2 * n + 6 * n + 4) * Real.exp (-(π * μ / 2) * Q)) G,
      (∀ y (hy : y ∈ ball (0 : Source n) T),
        Projectivization.mk ℂ (G y) (hg.2.1 y hy) = g (z + y)) ∧
      |total T S R E G - 1| + defect T S R E (μ * Q) G ≤ J * (δ + Q⁻¹) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        |band T S R E (μ * Q) η G - 1| ≤ J * (δ + Q⁻¹) / η ^ 2

def atScale (n : ℕ) (μ K κ : ℝ) : Prop :=
  ∃ C J : ℝ, 0 < C ∧ 0 ≤ J ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (f : Source n → Projectivization ℂ (Source d)) (c : Source n) (δ : ℝ),
    let Q := dimensionScale n d
    (∀ x ∈ ball c (Q ^ 3), HasHolomorphicLiftAt f x) → 0 ≤ δ → δ ≤ 1 →
    QuadraticBall.rms f c (Q ^ 3) ≤ ENNReal.ofReal ((1 + δ) * star μ K Q) →
    ∃ (z : Source n) (G : Source n → Source d), concentrated μ K κ C J δ f c z G

def quantitative (n : ℕ) (μ K : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ atScale n μ K κ

variable [NeZero n] {a : SchwartzMap (Source n) ℂ} {r : ℝ → ℝ}

/-- More generally the same assertion holds at the slope coefficient
for every admissible radial test with a simple zero. -/
theorem radial_at_scale {κ : ℝ} (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2)) :
    atScale n (squaredLength a) (2 * n * r 0 / (-deriv r 1)) κ := by
  obtain ⟨C,D,hC,hD,hcen⟩ := ConcentrationUpper.centered ha h0 har hsign hrad h1 hd hκ hr
  obtain ⟨J,hJ,hlow⟩ := ConcentrationLower.rigid ha h0 har hsign hrad h1 hd hκ hr
    C hC.le (1 + 2 * n + 6 * n + 4) D hD
  refine ⟨C,J,hC,hJ,?_⟩
  filter_upwards [hcen,hlow,eventually_gt_atTop (0 : ℕ)] with d hc hl hd'
  intro f c δ Q hf hδ hδ' he
  have hQ : 0 < Q := dimensionScale_pos n hd'
  have hμ := length_pos ha h0
  have hx : 0 < squaredLength a * Q + 1 / π := by positivity
  have hm : 0 ≤ (1 + δ) * star (squaredLength a) (2 * n * r 0 / (-deriv r 1)) Q := by
    unfold star
    positivity
  obtain ⟨hf',hi,he'⟩ := ConcentrationBand.near_translate (pow_pos hQ 3) hm f c hf he
  rw [star, ← exponent_eq a] at he'
  obtain ⟨z,hz,G,hg,hg',hu⟩ := hc (fun y => f (c + y)) δ hf' hi hδ hδ' he'
  have hb := hl G _ δ hg (Real.sqrt_pos.mpr hx) (Real.sq_sqrt hx.le) hδ hδ' hu
  simp only [exponent_eq] at hg hb
  exact ⟨z,G,hz,hg,hg',hb⟩

theorem radial (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (h1 : r 1 = 0) (hd : deriv r 1 < 0) :
    quantitative n (squaredLength a) (2 * n * r 0 / (-deriv r 1)) := by
  obtain ⟨κ,hκ,hr⟩ := Chapter20LocalSlope.choose_scale (exponent_pos ha h0)
  exact ⟨κ,hκ,radial_at_scale ha h0 har hsign hrad h1 hd hκ hr⟩

/-- Any fixed admissible width parameter works. -/
theorem corollary_20_12_at_scale {κ : ℝ} {ι : Type*} [Fintype ι]
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hμ : 0 < μ)
    (hsharp : (a 0).re = μ ^ n * (𝓕 a 0).re)
    (b : Basis ι ℝ (Source n)) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    (s : Finset (ι → ℤ)) (hmin : ∀ i, i ≠ 0 → μ ≤ ‖point b i‖ ^ 2)
    (hs : ∀ i, i ∈ s ↔ ‖point b i‖ ^ 2 = μ)
    (hκ : 0 < κ) (hr : π * μ / 2 < π / (32 * κ ^ 2)) :
    atScale n μ s.card κ := by
  obtain ⟨h1,_,hd,hK⟩ := LatticeKissing.kissing33 ha h0 hsign hrad hμ hsharp b hvol s hmin hs
  have he := LatticeKissing.length_eq ha h0 hμ hsharp
  have hr' : exponent a < π / (32 * κ ^ 2) := by rwa [exponent_eq, he]
  simpa only [he, hK] using radial_at_scale ha h0 har hsign hrad h1 hd hκ hr'

/-- Corollary 20.12 for a sharp test and a covolume-one lattice.
The cardinality is that of the entire shortest shell. -/
theorem corollary_20_12 {ι : Type*} [Fintype ι]
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hμ : 0 < μ)
    (hsharp : (a 0).re = μ ^ n * (𝓕 a 0).re)
    (b : Basis ι ℝ (Source n)) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    (s : Finset (ι → ℤ)) (hmin : ∀ i, i ≠ 0 → μ ≤ ‖point b i‖ ^ 2)
    (hs : ∀ i, i ∈ s ↔ ‖point b i‖ ^ 2 = μ) :
    quantitative n μ s.card := by
  obtain ⟨h1,_,hd,hK⟩ := LatticeKissing.kissing33 ha h0 hsign hrad hμ hsharp b hvol s hmin hs
  simpa only [LatticeKissing.length_eq ha h0 hμ hsharp, hK] using
    radial ha h0 har hsign hrad h1 hd

/-- A single sequence of lifts works for every admissible sequence
of band widths. No separate convergence hypothesis on δ is needed. -/
theorem shrinking_bands (h : quantitative n μ K)
    (f : ∀ d : ℕ, 0 < d → Source n → Projectivization ℂ (Source d))
    (c : ℕ → Source n) (δ : ℕ → ℝ)
    (hnear : ∀ᶠ d : ℕ in atTop, ∃ hd : 0 < d, let Q := dimensionScale n d
      (∀ x ∈ ball (c d) (Q ^ 3), HasHolomorphicLiftAt (f d hd) x) ∧
      0 ≤ δ d ∧ δ d ≤ 1 ∧
      QuadraticBall.rms (f d hd) (c d) (Q ^ 3) ≤ ENNReal.ofReal ((1 + δ d) * star μ K Q)) :
    ∃ (κ C J : ℝ) (z : ℕ → Source n) (G : ∀ d : ℕ, Source n → Source d),
      0 < κ ∧ 0 < C ∧ 0 ≤ J ∧
      (∀ᶠ d : ℕ in atTop, ∃ hd : 0 < d,
        concentrated μ K κ C J (δ d) (f d hd) (c d) (z d) (G d)) ∧
      ∀ η : ℕ → ℝ, (∀ᶠ d : ℕ in atTop, 0 < η d ∧ η d ≤ 1) →
        Tendsto (fun d => (η d) ^ 2 / (δ d + (dimensionScale n d)⁻¹)) atTop atTop →
        Tendsto (fun d => let Q := dimensionScale n d
          band (Q ^ 2) (width κ Q) (Real.sqrt (μ * Q + 1 / π)) (star μ K Q) (μ * Q)
            (η d) (G d)) atTop (𝓝 1) := by
  obtain ⟨κ,hκ,C,J,hC,hJ,hq⟩ := h
  have hx : ∀ᶠ d : ℕ in atTop, ∃ (z : Source n) (G : Source n → Source d),
      ∃ hd : 0 < d, concentrated μ K κ C J (δ d) (f d hd) (c d) z G := by
    filter_upwards [hnear,hq] with d hn hd
    obtain ⟨hp,hf,hδ,hδ',he⟩ := hn
    obtain ⟨z,G,hg⟩ := hd (f d hp) (c d) (δ d) hf hδ hδ' he
    exact ⟨z,G,hp,hg⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  choose! z G hg using hN
  have ht := eventually_atTop.2 ⟨N,hg⟩
  refine ⟨κ,C,J,z,G,hκ,hC,hJ,ht,fun η hη hr => ?_⟩
  refine ConcentrationBand.tendsto_band (fun d => (dimensionScale n d) ^ 2)
    (fun d => width κ (dimensionScale n d))
    (fun d => Real.sqrt (μ * dimensionScale n d + 1 / π))
    (fun d => star μ K (dimensionScale n d)) (fun d => μ * dimensionScale n d)
    δ η G (C := J) ?_ hr hη
  filter_upwards [ht] with d hd
  obtain ⟨_,_,_,_,_,hb⟩ := hd
  exact hb

end
end SedenionicHopf.Chapter20Concentration
