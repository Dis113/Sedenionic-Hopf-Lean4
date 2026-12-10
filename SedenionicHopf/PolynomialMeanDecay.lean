import SedenionicHopf.PolynomialMeanBall
import SedenionicHopf.ExponentialAbsorption

/-!
# Uniform exponential decay from an actual mean and fixed-order Taylor estimates

For every strict loss in exponential rate, one sufficiently high fixed
Taylor order suffices. The polynomial norm-equivalence constant may
depend on this order; no estimate of its growth with the order is used.
Consequently this module proves the strict-rate conclusion, without
asserting the stronger exact-rate polynomial-loss estimate.
-/

namespace SedenionicHopf.PolynomialMeanDecay

open MeasureTheory Metric Set Filter
open scoped Topology

noncomputable section

/-- Choose one fixed Taylor order and one shrinking-ball rate so both
the rescaled mean and the Taylor error decay faster than the requested
strictly smaller rate. -/
theorem exists_fixed_order_rates (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k : ℕ, 0 < k ∧ ∃ β : ℝ, 0 < β ∧
      a < b - (m : ℝ) * β ∧ a < (k : ℝ) * β := by
  let β := (b - a) / (2 * ((m : ℝ) + 1))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdenom : 0 < 2 * ((m : ℝ) + 1) := by positivity
  have hβ : 0 < β := div_pos (sub_pos.mpr hab) hdenom
  have hβeq : β * (2 * ((m : ℝ) + 1)) = b - a :=
    div_mul_cancel₀ _ (ne_of_gt hdenom)
  have hrate : a < b - (m : ℝ) * β := by nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a / β)
  have hkβ : a < (k : ℝ) * β := (div_lt_iff₀ hβ).mp hk
  have hk0 : 0 < k := by
    by_contra hn
    have hkz : k = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hkz, Nat.cast_zero, zero_mul] at hkβ
    exact (not_lt_of_ge ha.le) hkβ
  exact ⟨k, hk0, β, hβ, hrate, hkβ⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An actual nonnegative analytic function with exponentially small
normalized integral and uniform fixed-order Taylor remainder is
exponentially small throughout the inner ball. The order is selected
before the Taylor constant and radius, and the threshold before the
function. The real source dimension is fixed; no target dimension
occurs in any of the constants.

The remainder hypothesis is an analytic estimate on the actual Taylor
series, not a mean-to-pointwise hypothesis. In the projective
application it is supplied by uniform local analytic charts. -/
theorem exists_uniform_mean_decay_threshold (H : ℝ) (hH : 0 < H)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k : ℕ, 0 < k ∧ ∀ A ρ : ℝ, 0 ≤ A → 0 < ρ →
      ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀, ∀ f : E → ℝ,
        Continuous f → (∀ y : E, 0 ≤ f y) →
        (∫ y in ball (0 : E) (H * Q ^ 2), f y ∂μ) /
          μ.real (ball (0 : E) (H * Q ^ 2)) ≤ Real.exp (-b * Q) →
        (∀ x : E, ‖x‖ ≤ (H / 2) * Q ^ 2 →
          ∃ p : FormalMultilinearSeries ℝ E ℝ, HasFPowerSeriesAt f p x ∧
            ∀ h : E, ‖h‖ ≤ ρ →
              ‖f (x + h) - p.partialSum k h‖ ≤ A * ‖h‖ ^ k) →
        ∀ x : E, ‖x‖ ≤ (H / 2) * Q ^ 2 → f x ≤ Real.exp (-a * Q) := by
  let m := Module.finrank ℝ E
  obtain ⟨k, hk, β, hβ, hrate₁, hrate₂⟩ := exists_fixed_order_rates m ha hab
  obtain ⟨D, hD, hbound⟩ := PolynomialMeanBall.exists_largeBall_mean_remainder_bound μ hk
  refine ⟨k, hk, ?_⟩
  intro A ρ hA hρ
  have he₁ := ExponentialAbsorption.eventually_pow_mul_exp_le
    (2 * D * H ^ m) (2 * m) hrate₁
  have he₂ := ExponentialAbsorption.eventually_pow_mul_exp_le
    (2 * D * A) 0 hrate₂
  have hrt : Tendsto (fun Q : ℝ => Real.exp (-β * Q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
  have hrsmall : ∀ᶠ Q : ℝ in atTop,
      Real.exp (-β * Q) < min ρ (H / 4) :=
    hrt.eventually (gt_mem_nhds (lt_min hρ (by positivity)))
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (he₁.and (he₂.and hrsmall))
  refine ⟨max 1 Q₁, le_max_left _ _, ?_⟩
  intro Q hQ f hf hnonneg hmean hTaylor x hx
  have hQone : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQsq : 1 ≤ Q ^ 2 := by nlinarith
  obtain ⟨h₁, h₂, hrs⟩ := hQ₁ Q ((le_max_right _ _).trans hQ)
  let r := Real.exp (-β * Q)
  have hr : 0 < r := Real.exp_pos _
  have hrρ : r ≤ ρ := (hrs.trans_le (min_le_left _ _)).le
  have hrH : r < H / 4 := hrs.trans_le (min_le_right _ _)
  have hmargin : r + ‖x‖ < H * Q ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hQsq hH.le
    nlinarith
  obtain ⟨p, hp, herr⟩ := hTaylor x hx
  have hremainder (h : E) (hh : ‖h‖ ≤ r) :
      ‖f (x + h) - p.partialSum k h‖ ≤ A * r ^ k := by
    calc
      _ ≤ A * ‖h‖ ^ k := herr h (hh.trans hrρ)
      _ ≤ A * r ^ k := by gcongr
  have hint : IntegrableOn f (ball (0 : E) (H * Q ^ 2)) μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (H * Q ^ 2))).mono_set
      ball_subset_closedBall
  have hfx := hbound f p x hp r (H * Q ^ 2) A (Real.exp (-b * Q)) hr
    (Real.exp_pos _).le hf.continuousOn hint hnonneg hmargin hmean hremainder
  have hexppow : r ^ k = Real.exp (-((k : ℝ) * β) * Q) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexpcombine : (r ^ m)⁻¹ * Real.exp (-b * Q) =
      Real.exp (-(b - (m : ℝ) * β) * Q) := by
    dsimp [r]
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hscale : (H * Q ^ 2) ^ m * (r ^ m)⁻¹ * Real.exp (-b * Q) =
      H ^ m * Q ^ (2 * m) * Real.exp (-(b - (m : ℝ) * β) * Q) := by
    rw [mul_pow, ← pow_mul, mul_assoc, hexpcombine]
  change f x ≤ D * ((H * Q ^ 2) ^ m * (r ^ m)⁻¹ * Real.exp (-b * Q) +
    A * r ^ k) at hfx
  rw [hscale, hexppow] at hfx
  simp only [pow_zero, mul_one] at h₂
  nlinarith

/-- The same uniform estimate at the actual Chapter 20 scale
`Q = d^(1/n)`. The target-dimension threshold is chosen before the
function and its Taylor expansions. -/
theorem exists_uniform_dimension_mean_decay_threshold (n : ℕ) (hn : 0 < n)
    (H : ℝ) (hH : 0 < H) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k : ℕ, 0 < k ∧ ∀ A ρ : ℝ, 0 ≤ A → 0 < ρ →
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ f : E → ℝ,
        Continuous f → (∀ y : E, 0 ≤ f y) →
        (∫ y in ball (0 : E) (H * ExponentialAbsorption.dimensionScale n d ^ 2), f y ∂μ) /
          μ.real (ball (0 : E) (H * ExponentialAbsorption.dimensionScale n d ^ 2)) ≤
            Real.exp (-b * ExponentialAbsorption.dimensionScale n d) →
        (∀ x : E, ‖x‖ ≤ (H / 2) * ExponentialAbsorption.dimensionScale n d ^ 2 →
          ∃ p : FormalMultilinearSeries ℝ E ℝ, HasFPowerSeriesAt f p x ∧
            ∀ h : E, ‖h‖ ≤ ρ →
              ‖f (x + h) - p.partialSum k h‖ ≤ A * ‖h‖ ^ k) →
        ∀ x : E, ‖x‖ ≤ (H / 2) * ExponentialAbsorption.dimensionScale n d ^ 2 →
          f x ≤ Real.exp (-a * ExponentialAbsorption.dimensionScale n d) := by
  obtain ⟨k, hk, hthreshold⟩ := exists_uniform_mean_decay_threshold μ H hH ha hab
  refine ⟨k, hk, ?_⟩
  intro A ρ hA hρ
  obtain ⟨Q₀, _, hQ₀⟩ := hthreshold A ρ hA hρ
  have he := (ExponentialAbsorption.tendsto_dimensionScale n hn).eventually
    (eventually_ge_atTop Q₀)
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.mp he
  refine ⟨max 1 d₁, le_max_left _ _, ?_⟩
  intro d hd
  exact hQ₀ (ExponentialAbsorption.dimensionScale n d)
    (hd₁ d ((le_max_right _ _).trans hd))

end

end SedenionicHopf.PolynomialMeanDecay
