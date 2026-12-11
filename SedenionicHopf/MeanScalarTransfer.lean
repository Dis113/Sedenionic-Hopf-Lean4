import SedenionicHopf.WindowDecay
import SedenionicHopf.ProjectiveTranslation
import SedenionicHopf.ProjectiveCapacity

/-!
# Scalar and translation steps for Theorem 20.13

Balancing the spectral power of the radius against the first moment
gives the factor Q^(3/2 - n). A translated local estimate at a single
radius suffices for the capacity bound.
-/

namespace SedenionicHopf.MeanScalarTransfer

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay UniformProjectiveChart
  ProjectiveMetric ProjectiveTranslation Chapter20MeanDeficit ProjectiveCapacity

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem balance (n : ℕ) [NeZero n] {μ Q : ℝ} (hμ : 0 < μ) (hQ : 1 ≤ Q) :
    let R := Real.sqrt (μ * Q + 1)
    R ^ (2*n-1) * Q ^ (3/2 - (n : ℝ)) ≤
      (Real.sqrt (μ + 1) ^ (2*n-1) / μ) * R ^ 2 := by
  intro R
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hr : R ≤ Real.sqrt (μ + 1) * Real.sqrt Q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hq : Real.sqrt Q ^ (2*n-1) * Q ^ (3/2 - (n : ℝ)) = Q := by
    have hn : 1 ≤ 2 * n := by have := NeZero.pos n; omega
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
      Nat.cast_sub hn]
    push_cast
    rw [show (1 / 2 : ℝ) * (2 * n - 1) + (3 / 2 - n) = 1 by ring, Real.rpow_one]
  have hR : Q ≤ R ^ 2 / μ := by
    rw [le_div_iff₀ hμ, show R ^ 2 = μ * Q + 1 from Real.sq_sqrt (by positivity)]
    linarith
  calc
    _ ≤ (Real.sqrt (μ + 1) * Real.sqrt Q) ^ (2*n-1) * Q ^ (3/2 - (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (by positivity)
    _ = Real.sqrt (μ + 1) ^ (2*n-1) * Q := by rw [mul_pow, mul_assoc, hq]
    _ ≤ Real.sqrt (μ + 1) ^ (2*n-1) * (R ^ 2 / μ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

private theorem saving (n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Q * Q⁻¹ ^ (2*n) ≤ Q ^ (3/2 - (n : ℝ)) := by
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  calc
    _ = Q ^ (1 + -((2*n : ℕ) : ℝ)) := by
      rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hQ
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A local statement on an origin-centered ball gives the same bound
for every center and for the capacity gap. -/
theorem global_transfer {n d : ℕ} [NeZero n] {δ L : ℝ} (hδ : δ ≤ 1) (hL : 0 < L)
    (h : ∀ f : Source n → Projectivization ℂ (Source d),
      (∀ y ∈ ball (0 : Source n) L, HasContractiveMetricAt f y) → δ ≤ meanDeficit f L) :
    δ ≤ 1 - capacity n d ∧
      ∀ (z : Source n) (f : Source n → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z L, HasContractiveMetricAt f y) → δ ≤ meanDeficitAt f z L := by
  have ht (z : Source n) (f : Source n → Projectivization ℂ (Source d))
      (hf : ∀ y ∈ ball z L, HasContractiveMetricAt f y) : δ ≤ meanDeficitAt f z L := by
    have hg := h (fun y => f (z + y)) fun y hy =>
      translate_contractive z y (hf _ (by simpa [mem_ball, dist_eq_norm] using hy))
    unfold meanDeficit at hg
    simp_rw [translate_deficit] at hg
    rw [integral_ball_translate, ← Measure.addHaar_real_ball_center volume z L] at hg
    exact hg
  refine ⟨?_, ht⟩
  have hc := capacity_le_of_mean_deficit n d hδ hL
    (fun f hf z => ht z f (fun y _ => hf y))
  linarith

/-- The spectral and physical inequalities force the full polynomial
prefactor after absorbing the error of order Q^(-2n). -/
theorem lower (n : ℕ) [NeZero n] {B κ μ b K A D : ℝ}
    (_hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b) (hK : 0 < K)
    (hA : 0 ≤ A) (_hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ Q : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε →
      let V := (width κ Q ^ 2 / 2) ^ n
      let R := Real.sqrt (μ * Q + 1)
      let E := Real.exp (-B * Q)
      b * V * R ^ 2 * E ≤ K * R ^ (2*n-1) * (A * V * ε + D * (Q⁻¹ ^ (2*n) * E)) →
        c * Q ^ (3/2 - (n : ℝ)) * E ≤ ε := by
  let C := Real.sqrt (μ + 1) ^ (2*n-1) / μ
  have hC : 0 < C := by unfold C; positivity
  let c := min 1 (b / 2 / (K * (A + 1) * C))
  have hc : 0 < c := by unfold c; positivity
  have hc' : K * (A + 1) * c * C ≤ b / 2 := by
    rw [show K * (A + 1) * c * C = c * (K * (A + 1) * C) by ring]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs : ∀ᶠ Q : ℝ in atTop, 2 ≤ width κ Q :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ).eventually
      (eventually_ge_atTop 2)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (D / c)]
    with Q hS hQ hq
  intro ε _ V R E h
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hV : 1 ≤ V := one_le_pow₀ (by nlinarith : 1 ≤ width κ Q ^ 2 / 2)
  have hv := zero_lt_one.trans_le hV
  have hR : 0 < R := by unfold R; positivity
  have hE : 0 < E := Real.exp_pos _
  let t := Q ^ (3/2 - (n : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have herr : D * (Q⁻¹ ^ (2*n) * E) ≤ V * (c * t * E) := by
    rw [← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hV)
    apply mul_le_mul_of_nonneg_right _ hE.le
    calc
      _ ≤ Q * c * Q⁻¹ ^ (2*n) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hq) (by positivity)
      _ = c * (Q * Q⁻¹ ^ (2*n)) := by ring
      _ ≤ c * t := mul_le_mul_of_nonneg_left (saving n hQ) hc.le
  by_contra! he
  have hu : K * R ^ (2*n-1) * (A * V * ε + D * (Q⁻¹ ^ (2*n) * E)) ≤
      b / 2 * V * R ^ 2 * E := by
    calc
      _ ≤ K * R ^ (2*n-1) * (A * V * (c * t * E) + V * (c * t * E)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left he.le (by positivity)) herr) (by positivity)
      _ = K * (A + 1) * c * (R ^ (2*n-1) * t) * V * E := by ring
      _ ≤ K * (A + 1) * c * (C * R ^ 2) * V * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (balance n hμ hQ) (by positivity)) hv.le) hE.le
      _ = K * (A + 1) * c * C * (V * R ^ 2 * E) := by ring
      _ ≤ b / 2 * (V * R ^ 2 * E) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge (h.trans hu)) (by gcongr; linarith)

end

end SedenionicHopf.MeanScalarTransfer
