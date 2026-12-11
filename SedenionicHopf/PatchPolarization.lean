import SedenionicHopf.BargmannInput
import SedenionicHopf.Chapter20Polarization
import SedenionicHopf.ExponentialAbsorption

/-!
# Gaussian decay for nearby points of the controlled lift

At half the range of Lemma 20.4, its polarization remainder decays at
least as fast as its leading Gaussian. The two weighted norms are bounded
independently of both dimensions.
-/

namespace SedenionicHopf.PatchPolarization

open Filter Metric EuclideanWirtinger BargmannInput PolarizationScale ExponentialAbsorption
open scoped Real InnerProductSpace

noncomputable section

theorem penalty_lower {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (h : 2 * r ≤ Real.sqrt (2 * A / π)) : π * r ^ 2 / 2 ≤ penalty A r := by
  have ht := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (π / 2))
  rw [show Real.sqrt (2 * A / π) = 2 * height A by unfold height; ring,
    height_product hA] at ht
  unfold penalty
  calc
    _ = (Real.sqrt (π / 2) * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem weighted_inner {n d : ℕ} {T ε L : ℝ} {G : Source n → Source d}
    (hg : Good T ε G) (hε : ε ≤ 1) {z w : Source n}
    (hz : z ∈ ball 0 T) (hw : w ∈ ball 0 T) (hL : 0 ≤ L)
    (h : ‖⟪G z, G w⟫_ℂ‖ / (‖G z‖ * ‖G w‖) ≤ L) :
    ‖⟪(Real.exp (-π * ‖z‖ ^ 2 / 2)) • G z,
      (Real.exp (-π * ‖w‖ ^ 2 / 2)) • G w⟫_ℂ‖ ≤ 4 * L := by
  have hb := (div_le_iff₀ (mul_pos (norm_pos_iff.mpr (hg.2.1 z hz))
    (norm_pos_iff.mpr (hg.2.1 w hw)))).mp h
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  simp only [norm_mul, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-π * ‖z‖ ^ 2 / 2) * (Real.exp (-π * ‖w‖ ^ 2 / 2) *
        (L * (‖G z‖ * ‖G w‖))) := by gcongr
    _ = (weightedNorm G z * weightedNorm G w) * L := by unfold weightedNorm; ring
    _ ≤ (2 * 2) * L := mul_le_mul_of_nonneg_right
      (mul_le_mul (weighted_le hg hε hz) (weighted_le hg hε hw)
        (by unfold weightedNorm; positivity) (by norm_num)) hL
    _ = _ := by ring

/-- Local Gaussian estimate with a dimension-independent constant and threshold. -/
theorem near {B : ℝ} (hB : 0 < B) (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {n d : ℕ} {G : Source n → Source d},
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ z ∈ ball (0 : Source n) (Q ^ 2 / 4), ∀ w ∈ ball (0 : Source n) (Q ^ 2 / 4),
      ‖z - w‖ ≤ Real.sqrt (B / (4 * π)) * Real.sqrt Q →
      ‖⟪(Real.exp (-π * ‖z‖ ^ 2 / 2)) • G z, (Real.exp (-π * ‖w‖ ^ 2 / 2)) • G w⟫_ℂ‖ ≤
        K * Real.exp (-π * ‖z - w‖ ^ 2 / 2) := by
  have hc : 0 ≤ cost 1 := zero_le_one.trans (cost_ge zero_le_one)
  refine ⟨4 * (1 + cost 1 + cost 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (4 * B),
    eventually_pow_mul_exp_le C p (by linarith : B / 2 < B)] with Q hQ hB' hε
  intro n d G hg z hz w hw hzw
  let A := B / 2 * Q
  have hq : 0 < Q := by linarith
  have hA : 0 < A := by unfold A; positivity
  rw [neg_mul (B / 2)] at hε
  have hsmall := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA.le)
  have hAQ : 8 * A ≤ Q ^ 2 := by
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right hB' hq.le]
  have hr : 2 * ‖z - w‖ ≤ Real.sqrt (2 * A / π) := by
    refine (mul_le_mul_of_nonneg_left hzw (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le]
    unfold A
    have := Real.pi_pos
    field_simp
    ring
  have hp := penalty_lower hA.le (norm_nonneg _) hr
  have hb := Chapter20Polarization.polarization_bound hQ hA hAQ zero_le_one hg.1 hg.2.1
    (fun x hx => by rw [one_mul]; exact (hg.2.2 x hx).trans hε) hw hz
    (by rw [norm_sub_rev]; linarith [norm_nonneg (z - w)])
  rw [GrowingPolarization.sqrt_trace_eq, norm_sub_rev w z] at hb
  have hs : ball (0 : Source n) (Q ^ 2 / 4) ⊆ ball 0 (Q ^ 2) :=
    ball_subset_ball (by nlinarith [sq_nonneg Q])
  rw [mul_assoc 4]
  apply weighted_inner hg (hε.trans hsmall) (hs hz) (hs hw) (by positivity)
  refine hb.trans ?_
  rw [add_mul (1 + cost 1)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_right hc hsmall)) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc)

end
end SedenionicHopf.PatchPolarization
