import SedenionicHopf.DampSum

/-!
# Summing the planar annuli of Corollary 20.20

For a fixed positive power α the band weights decay at rate πα/2.
Inverting the power after summation leaves the logarithmic loss γ unchanged.
-/

namespace SedenionicHopf.MomentSumScalar

open scoped Real

noncomputable section

private def weight (α : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * Real.exp (-(π/2 * α) * i)

private theorem summable_weight {α : ℝ} (hα : 0 < α) : Summable (weight α) := by
  have hp : 0 < π/2 * α := by positivity
  change Summable (fun i => weight α i)
  simpa only [weight, pow_one, pow_zero, add_mul, one_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hp).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hp)

private theorem weight_nonneg (α : ℝ) (i : ℕ) : 0 ≤ weight α i := by
  unfold weight
  positivity

private theorem decay {l R N M α : ℝ} (hl : 1 ≤ l) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hα : 0 < α) (i : ℕ) :
    (M * (Real.exp (π*l*(R^2-i)/2) / R^2 * N)) ^ α ≤
      Real.exp (-(π/2 * α)*i) * (M * (Real.exp (π*l*R^2/2) / R^2 * N)) ^ α := by
  have he : Real.exp (π*l*(R^2-i)/2) ≤ Real.exp (-(π/2)*i) * Real.exp (π*l*R^2/2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le hl) (Nat.cast_nonneg (α := ℝ) i)]
  have h : M * (Real.exp (π*l*(R^2-i)/2) / R^2 * N) ≤
      Real.exp (-(π/2)*i) * (M * (Real.exp (π*l*R^2/2) / R^2 * N)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he (sq_nonneg R)) hN) hM).trans_eq ?_
    ring
  refine (Real.rpow_le_rpow (by positivity) h hα.le).trans_eq ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  ring_nf

/-- A lower bound uniform over all finite sets of contributing annuli. -/
theorem lower {b K γ α : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Finset ℕ) (u : ℕ → ℝ) {R l N : ℝ},
      1 ≤ R → 1 ≤ l → 0 ≤ N → b ≤ ∑ i ∈ s, ((i : ℝ)+1) * u i →
      (∀ i ∈ s, u i ≤ K * (Real.log (2*R) ^ γ *
        (Real.exp (π*l*(R^2-i)/2) / R^2 * N)) ^ α) →
      c * (R^2 / Real.log (2*R)^γ) * Real.exp (-(π*l*R^2/2)) ≤ N := by
  let W := ∑' i, weight α i
  have hw : 0 ≤ W := tsum_nonneg (weight_nonneg α)
  have hC : 0 < W*K+1 := by positivity
  refine ⟨(b / (W*K+1)) ^ α⁻¹, by positivity, ?_⟩
  intro s u R l N hr hl hn hu h
  let M := Real.log (2*R) ^ γ
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 < M := (Real.rpow_pos_of_pos h2 γ).trans_le
    (Real.rpow_le_rpow h2.le (Real.log_le_log (by norm_num) (by linarith)) hγ)
  have hr' := zero_lt_one.trans_le hr
  let X := M * (Real.exp (π*l*R^2/2) / R^2 * N)
  have hx : 0 ≤ X := by unfold X; positivity
  have hs : b ≤ W * (K * X^α) := by
    refine hu.trans (le_trans (Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (h i hi) (by positivity : 0 ≤ (i:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (decay hl hn hm.le hα i)
          hK) (by positivity))) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((summable_weight hα).sum_le_tsum s fun i _ => weight_nonneg α i) (by positivity))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by unfold weight X; ring)
  have h₀ : b / (W*K+1) ≤ X^α := by
    rw [div_le_iff₀ hC]
    linarith only [hs, Real.rpow_nonneg hx α]
  have h₁ := Real.rpow_le_rpow (by positivity) h₀ (inv_nonneg.mpr hα.le)
  rw [Real.rpow_rpow_inv hx hα.ne'] at h₁
  change _ * (R^2 / M) * _ ≤ N
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (by positivity)) (Real.exp_nonneg _)).trans_eq ?_
  unfold X
  rw [Real.exp_neg]
  field_simp

end
end SedenionicHopf.MomentSumScalar
