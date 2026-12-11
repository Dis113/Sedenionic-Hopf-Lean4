import SedenionicHopf.CapacityMonotone
import SedenionicHopf.Chapter20QuadraticLower

/-!
# Padding projective targets in Theorem 20.2

A complex linear isometry preserves the potential of every local
representative. Thus it preserves the entire discrepancy form and the
quadratic error before minimization over ball centers. In particular
an upper estimate for perfect powers transfers with the same constant
to all sufficiently large target dimensions.
-/

namespace SedenionicHopf.QuadraticPadding

open Filter EuclideanWirtinger ProjectiveHolomorphic MetricDiscrepancy
  ControlledHolomorphicGauge QuadraticAverage ExponentialAbsorption
open scoped Real ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d D : ℕ} {μ K : ℝ}

/-- The same pointwise Hilbert–Schmidt error after an isometric inclusion. -/
theorem hs_isometry (L : Source d →ₗᵢ[ℂ] Source D)
    {f : Source n → Projectivization ℂ (Source d)} {x : Source n}
    (hf : HasHolomorphicLiftAt f x) :
    let g := Projectivization.map L.toLinearMap L.injective ∘ f
    HasHolomorphicLiftAt g x ∧ hs g x = hs f x := by
  intro g
  obtain ⟨U,hU,hx,F,hF,h0,hr⟩ := hf
  have hd : DifferentiableOn ℂ (L ∘ F) U :=
    L.toContinuousLinearMap.differentiable.comp_differentiableOn hF
  have hne (y) (hy : y ∈ U) : (L ∘ F) y ≠ 0 :=
    (map_ne_zero_iff L L.injective).mpr (h0 y hy)
  have hrep (y) (hy : y ∈ U) : Projectivization.mk ℂ ((L ∘ F) y) (hne y hy) = g y := by
    dsimp only [g, Function.comp_apply]
    rw [← hr y hy]
    rfl
  refine ⟨⟨U,hU,hx,L ∘ F,hd,hne,hrep⟩,?_⟩
  have hp : potentialError (L ∘ F) = potentialError F := by
    funext y
    simp only [potentialError, Function.comp_apply, L.norm_map]
  have he (u w : Source n) : form g x u w = form f x u w := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [← form_apply_of_lift hU
        (FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hd) hne hrep hx,
      ← form_apply_of_lift hU
        (FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hF) h0 hr hx, hp]
  simp only [hs, he]

theorem cost_le {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasHolomorphicLiftAt f x) :
    cost n d ≤ liminf (minimalAverage f) atTop := by
  unfold cost
  exact iInf_le (fun g : {g : Source n → Projectivization ℂ (Source d) //
    ∀ x, HasHolomorphicLiftAt g x} => liminf (minimalAverage g.val) atTop) ⟨f,hf⟩

private theorem minimal_eq {f : Source n → Projectivization ℂ (Source d)}
    {g : Source n → Projectivization ℂ (Source D)} (h : hs f = hs g) :
    minimalAverage f = minimalAverage g := by
  funext R
  rw [minimalAverage, minimalAverage, h]

/-- Increasing the target dimension cannot increase the quadratic cost. -/
theorem cost_antitone (n : ℕ) : Antitone (cost n) := by
  intro d D hd
  obtain ⟨L⟩ := CapacityMonotone.exists_isometry hd
  unfold cost
  refine le_iInf fun f => ?_
  let g := Projectivization.map L.toLinearMap L.injective ∘ f.val
  have hg : ∀ x, HasHolomorphicLiftAt g x := fun x => (hs_isometry L (f.property x)).1
  have he : hs g = hs f.val := funext fun x => (hs_isometry L (f.property x)).2
  apply le_trans (cost_le hg)
  exact le_of_eq (congrArg (fun v : ℝ → ℝ≥0∞ => liminf v atTop) (minimal_eq he))

/-- Upper estimate at the dimensions of the theta systems. -/
def upperPowers (n : ℕ) (μ K : ℝ) : Prop :=
  ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ q : ℕ in atTop,
    cost n (q ^ n) ≤ ENNReal.ofReal ((π * μ * Real.sqrt K + F / q) * q *
      Real.exp (-(π * μ / 2) * q))

/-- The upper bound through every target size with q equal to the
integer part of the dimension scale. -/
def upper (n : ℕ) (μ K : ℝ) : Prop :=
  ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
    cost n d ≤ ENNReal.ofReal ((π * μ * Real.sqrt K + F / q) * q *
      Real.exp (-(π * μ / 2) * q))

variable [NeZero n]

theorem transfer {U : ℕ → ℝ≥0∞} (h : ∀ᶠ q : ℕ in atTop, cost n (q ^ n) ≤ U q) :
    ∀ᶠ d : ℕ in atTop, cost n d ≤ U ⌊dimensionScale n d⌋₊ := by
  have ht := tendsto_nat_floor_atTop.comp
    (tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n)))
  filter_upwards [ht.eventually h, eventually_gt_atTop (0 : ℕ)] with d hu hd
  have hm : ⌊dimensionScale n d⌋₊ ^ n ≤ d := by
    have hle := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (dimensionScale_pos n hd).le) n
    rw [ShellScales.dimension_eq] at hle
    exact_mod_cast hle
  exact (cost_antitone n hm).trans hu

theorem padded (h : upperPowers n μ K) : upper n μ K := by
  obtain ⟨F,hF,hu⟩ := h
  exact ⟨F,hF,transfer (U := fun q => ENNReal.ofReal ((π * μ * Real.sqrt K + F / q) * q *
    Real.exp (-(π * μ / 2) * q))) hu⟩

/-- Combining the two estimates gives equation const33 with an
explicit absolute error for the normalized real cost. -/
theorem asymptotic (hμ : 0 < μ) (hl : Chapter20QuadraticLower.lower n μ K)
    (hu : upperPowers n μ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
      |(cost n (q ^ n)).toReal / (q * Real.exp (-(π * μ / 2) * q)) -
        π * μ * Real.sqrt K| ≤ C / q := by
  obtain ⟨D,hD,hl⟩ := Chapter20QuadraticLower.perfect_powers hl
  obtain ⟨F,hF,hu⟩ := hu
  refine ⟨max D F, hD.trans (le_max_left _ _), ?_⟩
  filter_upwards [hl,hu,eventually_gt_atTop (0 : ℕ)] with q hlo hhi hq
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) * Real.exp (-(π * μ / 2) * q) := by positivity
  have hlow := ENNReal.toReal_mono (lt_of_le_of_lt hhi ENNReal.ofReal_lt_top).ne hlo
  have hhigh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc _ (q : ℝ)] at hhigh
  rw [ENNReal.toReal_ofReal'] at hlow
  have hleft := (le_max_left _ _).trans hlow
  rw [mul_assoc _ (q : ℝ)] at hleft
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add'.mpr
    exact ((div_le_iff₀ hp).mpr hhigh).trans (add_le_add (le_refl _)
      (div_le_div_of_nonneg_right (le_max_right _ _) hqp.le))
  · rw [sub_le_comm]
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) hqp.le) _).trans
      ((le_div_iff₀ hp).mpr hleft)

end
end SedenionicHopf.QuadraticPadding
