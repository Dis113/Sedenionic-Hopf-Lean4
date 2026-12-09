import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Uniform local lower bounds and averages on large balls

The final averaging step in the Fourier transfer argument is a measure
theoretic fact about actual Euclidean balls. We prove it by convolution
and Fubini, retaining the boundary-volume factor explicitly.
-/

namespace SedenionicHopf.BallAverages

open MeasureTheory Metric Set Filter
open scoped Convolution Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The indicator of the actual Euclidean ball, with constant value one. -/
def ballIndicator (r : ℝ) : V → ℝ := (ball (0 : V) r).indicator (fun _ => 1)

theorem integrable_ballIndicator (r : ℝ) : Integrable (ballIndicator (V := V) r) := by
  apply (integrable_indicator_iff measurableSet_ball).2
  exact integrableOn_const.2 (Or.inr measure_ball_lt_top)

theorem integral_ballIndicator (r : ℝ) :
    (∫ x, ballIndicator (V := V) r x) = volume.real (ball (0 : V) r) :=
  integral_indicator_one measurableSet_ball

/-- Convolution with a ball indicator is the unnormalized local average. -/
theorem ballIndicator_convolution (r : ℝ) (g : V → ℝ) (x : V) :
    (ballIndicator r ⋆ g) x = ∫ y in ball x r, g y := by
  rw [convolution_lsmul_swap, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  have he : x - y ∈ ball (0 : V) r ↔ y ∈ ball x r := by
    simp [mem_ball, dist_eq_norm, norm_sub_rev]
  by_cases hy : y ∈ ball x r
  · simp [ballIndicator, hy, he.mpr hy]
  · simp [ballIndicator, hy, mt he.mp hy]

theorem integrableOn_ball_of_bounded {g : V → ℝ} (hg : Measurable g)
    (hBound : ∀ x, ‖g x‖ ≤ 1) (c : V) (T : ℝ) :
    IntegrableOn g (ball c T) := by
  have hOne : IntegrableOn (fun _ : V => (1 : ℝ)) (ball c T) :=
    integrableOn_const.2 (Or.inr measure_ball_lt_top)
  exact hOne.mono' hg.aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall hBound)

/-- The finite-radius lower bound. If every radius-`r` ball has integral
at least `δ` times its volume, every larger ball retains the contribution
from centers at distance less than `T-r` from its center. -/
theorem integral_lower_bound {g : V → ℝ} (hg : Measurable g)
    (hgNonneg : ∀ x, 0 ≤ g x) (hBound : ∀ x, ‖g x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (δ : ℝ)
    (hLocal : ∀ x : V, δ * volume.real (ball (0 : V) r) ≤ ∫ y in ball x r, g y)
    (c : V) (T : ℝ) :
    δ * volume.real (ball c (T - r)) ≤ ∫ y in ball c T, g y := by
  let gT : V → ℝ := (ball c T).indicator g
  have hgT : Integrable gT :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_ball_of_bounded hg hBound c T)
  have hgTNonneg (x : V) : 0 ≤ gT x := by
    exact indicator_nonneg (fun x _ => hgNonneg x) x
  have hConv := (integrable_ballIndicator (V := V) r).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hgT
  have hConvNonneg (x : V) : 0 ≤ (ballIndicator r ⋆ gT) x := by
    rw [ballIndicator_convolution]
    exact setIntegral_nonneg measurableSet_ball (fun y _ => hgTNonneg y)
  have hLocalT (x : V) (hx : x ∈ ball c (T - r)) :
      δ * volume.real (ball (0 : V) r) ≤ (ballIndicator r ⋆ gT) x := by
    rw [ballIndicator_convolution]
    have hsub : ball x r ⊆ ball c T :=
      ball_subset_ball' (by have h := mem_ball.mp hx; linarith)
    have he : (∫ y in ball x r, gT y) = ∫ y in ball x r, g y := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      exact indicator_of_mem (hsub hy) g
    rw [he]
    exact hLocal x
  have hTotal : (δ * volume.real (ball (0 : V) r)) * volume.real (ball c (T - r)) ≤
      volume.real (ball (0 : V) r) * (∫ y in ball c T, g y) := by
    calc
      _ ≤ ∫ x in ball c (T - r), (ballIndicator r ⋆ gT) x :=
        setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne hLocalT
          hConv.integrableOn
      _ ≤ ∫ x, (ballIndicator r ⋆ gT) x :=
        setIntegral_le_integral hConv (Filter.Eventually.of_forall hConvNonneg)
      _ = _ := by
        rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
          (integrable_ballIndicator r) hgT, integral_ballIndicator]
        change volume.real (ball (0 : V) r) * (∫ y, (ball c T).indicator g y) = _
        rw [integral_indicator measurableSet_ball]
  have hvol : 0 < volume.real (ball (0 : V) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : V) hr).ne' measure_ball_lt_top.ne
  apply (mul_le_mul_left hvol).mp
  nlinarith [hTotal]

theorem volume_real_ball_pos (c : V) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball c r) :=
  ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne

variable [Nontrivial V]

/-- Euclidean ball volume, normalized by the unit ball. -/
theorem volume_real_ball_eq (c : V) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = r ^ Module.finrank ℝ V * volume.real (ball (0 : V) 1) := by
  simp [measureReal_def, InnerProductSpace.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

/-- The boundary loss is exactly the ratio of the inner and outer ball
volumes, uniformly in the center of the outer ball. -/
theorem average_lower_bound {g : V → ℝ} (hg : Measurable g)
    (hgNonneg : ∀ x, 0 ≤ g x) (hBound : ∀ x, ‖g x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (δ : ℝ)
    (hLocal : ∀ x : V, δ * volume.real (ball (0 : V) r) ≤ ∫ y in ball x r, g y)
    (c : V) {T : ℝ} (hT : r < T) :
    δ * ((T - r) / T) ^ Module.finrank ℝ V ≤
      (∫ y in ball c T, g y) / volume.real (ball c T) := by
  have hTpos : 0 < T := hr.trans hT
  have hvol := volume_real_ball_pos c hTpos
  have hUnit := volume_real_ball_pos (0 : V) (by norm_num : (0 : ℝ) < 1)
  calc
    _ = (δ * volume.real (ball c (T - r))) / volume.real (ball c T) := by
      rw [volume_real_ball_eq c (sub_nonneg.mpr hT.le), volume_real_ball_eq c hTpos.le,
        div_pow]
      field_simp [hUnit.ne', hTpos.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (integral_lower_bound hg hgNonneg hBound hr δ hLocal c T) hvol.le

/-- A fixed positive radius suffices to control all large-radius
averages, with a threshold independent of their centers. -/
theorem uniform_average_lower_bound {g : V → ℝ} (hg : Measurable g)
    (hgNonneg : ∀ x, 0 ≤ g x) (hBound : ∀ x, ‖g x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (δ : ℝ)
    (hLocal : ∀ x : V, δ * volume.real (ball (0 : V) r) ≤ ∫ y in ball x r, g y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ c : V,
      δ - ε ≤ (∫ y in ball c T, g y) / volume.real (ball c T) := by
  have hRatio : Tendsto (fun T : ℝ => 1 - r / T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
  have hLimit : Tendsto (fun T : ℝ => δ * (1 - r / T) ^ Module.finrank ℝ V)
      atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.mul (hRatio.pow (Module.finrank ℝ V))
  have hClose : ∀ᶠ T : ℝ in atTop,
      δ - ε < δ * (1 - r / T) ^ Module.finrank ℝ V :=
    (tendsto_order.1 hLimit).1 _ (by linarith)
  filter_upwards [hClose, eventually_gt_atTop r] with T hCloseT hT
  intro c
  have hTpos : 0 < T := hr.trans hT
  have he : 1 - r / T = (T - r) / T := by field_simp
  rw [he] at hCloseT
  exact hCloseT.le.trans (average_lower_bound hg hgNonneg hBound hr δ hLocal c hT)

/-- The energy form of the averaging step: uniform local mean deficit
implies a uniform upper bound for energy averages on all large balls. -/
theorem uniform_energy_upper_bound {e : V → ℝ} (he : Measurable e)
    (heNonneg : ∀ x, 0 ≤ e x) (heLe : ∀ x, e x ≤ 1)
    {r : ℝ} (hr : 0 < r) (δ : ℝ)
    (hLocal : ∀ x : V, δ * volume.real (ball (0 : V) r) ≤
      ∫ y in ball x r, (1 - e y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ c : V,
      (∫ y in ball c T, e y) / volume.real (ball c T) ≤ 1 - δ + ε := by
  have hgMeas : Measurable (fun x => 1 - e x) := measurable_const.sub he
  have hgNonneg (x : V) : 0 ≤ 1 - e x := sub_nonneg.mpr (heLe x)
  have hgBound (x : V) : ‖1 - e x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgNonneg x)]
    linarith [heNonneg x]
  have hEnergyBound (x : V) : ‖e x‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (heNonneg x)] using heLe x
  filter_upwards [uniform_average_lower_bound hgMeas hgNonneg hgBound hr δ hLocal hε,
    eventually_gt_atTop (0 : ℝ)] with T hT hTpos
  intro c
  have h := hT c
  have hi : (∫ y in ball c T, (1 - e y)) =
      volume.real (ball c T) - ∫ y in ball c T, e y := by
    rw [integral_sub (integrableOn_const.2 (Or.inr measure_ball_lt_top))
      (integrableOn_ball_of_bounded he hEnergyBound c T), setIntegral_const]
    simp
  rw [hi, sub_div, div_self (volume_real_ball_pos c hTpos).ne'] at h
  linarith

end
end SedenionicHopf.BallAverages
