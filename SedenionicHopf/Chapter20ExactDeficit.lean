import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.ExactMeanBall
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Exact exponential rate in the mean-to-pointwise step of Lemma 20.3

At fixed Taylor radius the error decreases geometrically with the order.
Choosing an order proportional to the dimension scale Q keeps the entire
exponent bQ, uniformly for all 0 < b ≤ B. The polynomial evaluation cost
is O(Q^(2n)) and the volume ratio is O(Q^(4n)).
-/

namespace SedenionicHopf.Chapter20ExactDeficit

open Metric MeasureTheory
open EuclideanWirtinger ExponentialAbsorption UniformProjectiveChart ProjectiveMetric
  AnalyticMetricDeficit ProjectiveDeficitTaylor Chapter20MeanGeometry Chapter20MeanDeficit

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The Taylor order depends only on the scale and rate bound. -/
theorem choose_order {ρ B b Q : ℝ} (hr : 0 < ρ) (hB : 0 < B) (hbB : b ≤ B) (hQ : 1 ≤ Q) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) + 1 ≤ (B / Real.log 2 + 2) * Q ∧
      2 * chartExtensionBound ρ * (ρ / 4)⁻¹ ^ k * (ρ / 8) ^ k ≤
        2 * chartExtensionBound ρ * Real.exp (-b * Q) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have harg : 0 < B / Real.log 2 * Q := mul_pos (div_pos hB hlog) hQp
  let k := ⌈B / Real.log 2 * Q⌉₊
  refine ⟨k, Nat.ceil_pos.mpr harg, ?_, ?_⟩
  · have hceil : (k : ℝ) < B / Real.log 2 * Q + 1 := Nat.ceil_lt_add_one harg.le
    linarith
  · have hrate : b * Q ≤ (k : ℝ) * Real.log 2 := by
      apply (div_le_iff₀ hlog).mp
      rw [mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbB hlog.le)
        hQp.le).trans (Nat.le_ceil _)
    have hhalf : (ρ / 4)⁻¹ * (ρ / 8) = (2 : ℝ)⁻¹ := by
      field_simp
      ring
    have hpow : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [mul_assoc, ← mul_pow, hhalf, inv_pow,
      hpow, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (chartExtensionBound_nonneg _))
    exact Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hrate)

private theorem margin {n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 1 ≤ Q)
    {x : Source n} (hx : ‖x‖ ≤ (meanRadiusFactor n / 2) * Q ^ 2) :
    deficitTaylorRadius + ‖x‖ < meanRadiusFactor n * Q ^ 2 := by
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.two_le_pi])
  have hr : chartRadius ≤ 1 := by
    rw [chartRadius, div_le_iff₀ (by linarith : 0 < 16 * Real.sqrt Real.pi)]
    linarith
  have hn' : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hH : 10 ≤ meanRadiusFactor n := by unfold meanRadiusFactor; linarith
  have hT := le_mul_of_one_le_right (meanRadiusFactor_pos hn).le (one_le_pow₀ hQ (n := 2))
  unfold deficitTaylorRadius
  linarith

/-- Interpolation cost for a common mean and Taylor error scale. -/
theorem interpolation_cost {k : ℕ} (m : ℕ) {Q H r A K ε z : ℝ}
    (hQ : 1 ≤ Q) (hH : 0 < H) (hr : 0 < r) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hk : (k : ℝ) + 1 ≤ K * Q) (hz : z ≤ A * ε) :
    ((k : ℝ) + 1) ^ m * 2 ^ m * ((H * Q ^ 2) ^ m * (r ^ m)⁻¹ * ε + z) ≤
      (K ^ m * 2 ^ m * (H ^ m * (r ^ m)⁻¹ + A)) * Q ^ (3 * m) * ε := by
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hb : (H * Q ^ 2) ^ m * (r ^ m)⁻¹ * ε + z ≤
      (H ^ m * (r ^ m)⁻¹ + A) * Q ^ (2 * m) * ε := by
    have hz' : z ≤ A * Q ^ (2 * m) * ε :=
      hz.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA (one_le_pow₀ hQ)) hε)
    calc
      _ ≤ (H * Q ^ 2) ^ m * (r ^ m)⁻¹ * ε + A * Q ^ (2 * m) * ε := add_le_add le_rfl hz'
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  calc
    _ ≤ ((k : ℝ) + 1) ^ m * 2 ^ m * ((H ^ m * (r ^ m)⁻¹ + A) * Q ^ (2 * m) * ε) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (K * Q) ^ m * 2 ^ m * ((H ^ m * (r ^ m)⁻¹ + A) * Q ^ (2 * m) * ε) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow, show 3 * m = m + 2 * m by omega, pow_add]; ring

/-- The mean deficit controls the pointwise deficit on the inner half-ball
at the same exponential rate. A single constant works for all rates up to
`B`, all positive target dimensions and all maps obeying the hypotheses. -/
theorem exists_uniform_dimension_threshold (n : ℕ) [NeZero n] {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ b : ℝ, 0 < b → b ≤ B →
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * dimensionScale n d ^ 2) ≤
          Real.exp (-b * dimensionScale n d) →
        ∀ x : Source n, ‖x‖ ≤ (meanRadiusFactor n / 2) * dimensionScale n d ^ 2 →
          projectiveDeficit f x ≤
            C * dimensionScale n d ^ (6 * n) * Real.exp (-b * dimensionScale n d) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hH := meanRadiusFactor_pos hn
  have hr := deficitTaylorRadius_pos
  have hA : 0 ≤ 2 * chartExtensionBound chartRadius :=
    mul_nonneg (by norm_num) (chartExtensionBound_nonneg _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(B / Real.log 2 + 2) ^ (2 * n) * 2 ^ (2 * n) *
    (meanRadiusFactor n ^ (2 * n) * (deficitTaylorRadius ^ (2 * n))⁻¹ +
      2 * chartExtensionBound chartRadius), ?_, ?_⟩
  · positivity
  intro d hd b _hb hbB f hf hmean x hx
  let Q := dimensionScale n d
  have hQ : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
  obtain ⟨k, hk, horder, htail⟩ := choose_order chartRadius_pos hB hbB hQ
  obtain ⟨p, hp, herr⟩ := exists_projectiveDeficit_powerSeries_bound hn hf x k
  have herror (h : Source n) (hh : ‖h‖ ≤ deficitTaylorRadius) :
      ‖projectiveDeficit f (x + h) - p.partialSum k h‖ ≤
        deficitTaylorConstant k * deficitTaylorRadius ^ k :=
    (herr h hh).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh k)
      (deficitTaylorConstant_nonneg k))
  have hcont := continuous_projectiveDeficit (fun y => (hf y).hasHolomorphicLiftAt)
  have hint : IntegrableOn (projectiveDeficit f)
      (ball (0 : Source n) (meanRadiusFactor n * Q ^ 2)) volume :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Source n) _)).mono_set ball_subset_closedBall
  have hpoint := ExactMeanBall.largeBall_mean_remainder_bound (volume : Measure (Source n))
    hk (projectiveDeficit f) p x hp deficitTaylorRadius (meanRadiusFactor n * Q ^ 2)
    (deficitTaylorConstant k) (Real.exp (-b * Q)) hr (Real.exp_pos _).le
    hcont.continuousOn hint (fun y => projectiveDeficit_nonneg (hf y))
    (margin hn hQ hx) hmean herror
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [hdim] at hpoint
  rw [show 6 * n = 3 * (2 * n) by omega]
  exact hpoint.trans (interpolation_cost (2 * n) hQ hH hr hA (Real.exp_pos _).le horder htail)

end
end SedenionicHopf.Chapter20ExactDeficit
