import SedenionicHopf.MeanPhysical

/-!
# Weighted trace estimates for arbitrary finite error moments

The centered integral uses W^p on the ball. Only the terminal
potential is estimated with the larger integrable majorant W.
-/

namespace SedenionicHopf.MomentPhysical

open MeasureTheory Metric Filter EuclideanWirtinger WindowSymbol GaussianWindowNorms
  MetricDiscrepancy ControlledHolomorphicGauge BargmannInput UniformProjectiveChart
  ProjectiveHolomorphic ProjectiveMetric HermitianTraceBound
open scoped Real ContDiff ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {U : Source n → ℝ} {G : Source n → Source d}
  {f : Source n → Projectivization ℂ (Source d)} {T S ε C p : ℝ}

/-- An integral majorant for the p-th power of the norm. -/
theorem majorant (hp : 0 < p) {u : Source n → ℂ} {w : Source n → ℝ}
    (hi : Integrable w) (h : ∀ x, ‖u x‖ ^ p ≤ w x) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ((∫ x, w x) ^ p⁻¹) := by
  have hw (x) : 0 ≤ w x := (Real.rpow_nonneg (norm_nonneg _) _).trans (h x)
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg hw) (by positivity), ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall hw)]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  exact ENNReal.ofReal_le_ofReal (h x)

theorem weighted (hp : 0 < p) {u : Source n → ℂ} {w : Source n → ℝ}
    (hi : Integrable w) (hw : ∀ x, 0 ≤ w x) (hC : 0 ≤ C)
    (h : ∀ x, ‖u x‖ ^ p ≤ C ^ p * w x) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * (∫ x, w x) ^ p⁻¹) := by
  have ht := majorant hp (hi.const_mul _) h
  rwa [integral_const_mul,Real.mul_rpow (by positivity) (integral_nonneg hw),
    Real.rpow_rpow_inv hC hp.ne'] at ht

theorem terminal (hp : 1 ≤ p)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G) (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x)
    (hS : 1 ≤ S) (hε : 0 ≤ ε) :
    Integrable (fun x => (↑(U x * potentialError G x) : ℂ)) ∧
    eLpNorm (fun x => (↑(U x * potentialError G x) : ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (ε * (S ^ 2) ^ n)) := by
  have hs := zero_lt_one.trans_le hS
  have h := zero_lt_one.trans_le hp
  obtain ⟨hw,he⟩ := gaussian (n := n) (sq_pos_of_pos hs)
  refine ⟨(MeanPhysical.terminal hU hg hC hm hs hε).1, ?_⟩
  rw [← mul_assoc]
  refine le_trans (weighted (w := W S) h hw (fun _ => (Real.exp_pos _).le)
    (mul_nonneg hC hε) ?_) (ENNReal.ofReal_le_ofReal ?_)
  · intro x
    have hl : W S x ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
      (sq_nonneg _))
    have hz : 0 ≤ W S x := (Real.exp_pos _).le
    refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ h.le :
      _ ≤ (C * ε * W S x) ^ p) ?_
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      by_cases hx : x ∈ ball 0 T
      · rw [mul_right_comm C]
        exact mul_le_mul (hm x) (hg.2.2 x hx) (abs_nonneg _) (mul_nonneg hC hz)
      · rw [image_eq_zero_of_nmem_tsupport (fun he' => hx (hU.2.2 he')),abs_zero,zero_mul]
        positivity
    · rw [Real.mul_rpow (by positivity) hz]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hz hl hp) (by positivity)
  · change C * ε * (∫ x : Source n, Real.exp (-π * ‖x‖ ^ 2 / S ^ 2)) ^ p⁻¹ ≤ _
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le
      (one_le_pow₀ (one_le_pow₀ hS)) (inv_le_one_of_one_le₀ hp)) (by positivity)

def mass (p T S : ℝ) (f : Source n → Projectivization ℂ (Source d)) : ℝ :=
  (∫ x in ball (0 : Source n) T, W S x ^ p * |projectiveDeficit f x| ^ p) ^ p⁻¹

theorem mass_nonneg (p T S : ℝ) (f : Source n → Projectivization ℂ (Source d)) :
    0 ≤ mass p T S f :=
  Real.rpow_nonneg (integral_nonneg fun _ => mul_nonneg
    (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)) _

variable [NeZero n]

theorem bound_abs (hp : 0 < p)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y)
    (hi : IntegrableOn (fun x => W S x ^ p * |projectiveDeficit f x| ^ p) (ball 0 T))
    (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x) :
    Integrable (fun x => ∑ j : Fin n, entry U (potentialError G) j j x) ∧
    eLpNorm (fun x => ∑ j : Fin n, entry U (potentialError G) j j x)
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * (π * n * mass p T S f)) := by
  constructor
  · apply integrable_finset_sum
    intro j _
    obtain ⟨hs,hc⟩ := entry_regular hU.1 hU.2.1 hU.2.2 (BargmannInput.smooth hg) j j
    exact hs.continuous.integrable_of_hasCompactSupport hc
  unfold mass
  rw [← mul_assoc, ← integral_indicator measurableSet_ball]
  refine weighted hp ((integrable_indicator_iff measurableSet_ball).mpr hi)
    (Set.indicator_nonneg fun x _ => mul_nonneg
      (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)) (by positivity) ?_
  intro x
  by_cases hx : x ∈ ball 0 T
  · rw [Set.indicator_of_mem hx, MeanPhysical.trace_eq hg hrep U hx, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_neg, abs_mul, Nat.abs_cast]
    have hw : 0 ≤ W S x := (Real.exp_pos _).le
    rw [← Real.mul_rpow hw (abs_nonneg _), ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hp.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hm x) Real.pi_pos.le)
      (le_refl (n * |projectiveDeficit f x|)) (by positivity)
      (mul_nonneg (mul_nonneg hC hw) Real.pi_pos.le)).trans_eq (by ring)
  · have hu := image_eq_zero_of_nmem_tsupport (fun h => hx (hU.2.2 h))
    simp [entry,hu,hx,Real.zero_rpow hp.ne']

end
end SedenionicHopf.MomentPhysical
