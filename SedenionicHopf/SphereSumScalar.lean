import SedenionicHopf.DampPlateau

/-!
# Summing the undamped directional estimates for Theorem 20.19

The cap radius gives an exact exponential in the band index. After
taking the cube root the common weight is summable, independently of
the chosen finite set of bands. The tube factor stays inside the cube
root and contributes linearly to the final lower bound.
-/

namespace SedenionicHopf.SphereSumScalar

open scoped Real

noncomputable section

-- The same summable envelope as in the one-dimensional damped estimate.
private def weight (i : ℕ) : ℝ := ((i : ℝ) + 1) * Real.exp (-(π/6) * i)

private theorem summable_weight : Summable weight := by
  have hp : 0 < π/6 := by positivity
  change Summable (fun i => weight i)
  simpa only [weight, pow_one, pow_zero, add_mul, one_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hp).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hp)

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  positivity

private theorem decay {l R V N M : ℝ} (hl : 1 ≤ l) (hN : 0 ≤ N) (hV : 0 < V)
    (hM : 0 ≤ M) {i : ℕ} (hi : (i:ℝ) ≤ R^2/2) :
    (M * (DampPlateau.factor R (l*Real.sqrt (R^2-i)) l * N / V))^(1/3:ℝ) ≤
      Real.exp (-(π/6)*i) * (Real.exp (π*l*R^2/2) / R^2 * (M * (N/V)))^(1/3:ℝ) := by
  have hl' := zero_lt_one.trans_le hl
  rw [DampPlateau.factor, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ R^2-(i:ℝ)),
    show π*(l^2*(R^2-(i:ℝ)))/(2*l) = π*l*(R^2-i)/2 by field_simp; ring]
  have he : Real.exp (π*l*(R^2-i)/2) ≤ Real.exp (-(π/2)*i) * Real.exp (π*l*R^2/2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le hl) (Nat.cast_nonneg (α := ℝ) i)]
  have h : M * (Real.exp (π*l*(R^2-i)/2) / R^2 * N / V) ≤
      Real.exp (-(π/2)*i) * (Real.exp (π*l*R^2/2) / R^2 * (M * (N/V))) := by
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (sq_nonneg R)) hN)
      hV.le) hM) (le_of_eq ?_)
    ring
  refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1/3)).trans_eq ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  ring_nf

/-- A lower bound for the tube factor times the normalized first moment.
No logarithmic correction enters the sum over bands. -/
theorem lower {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Finset ℕ) (u : ℕ → ℝ) {R l N V M : ℝ},
      1 ≤ R → 1 ≤ l → 0 ≤ N → 0 < V → 0 ≤ M → b ≤ ∑ i ∈ s, ((i:ℝ)+1) * u i →
      (∀ i ∈ s, (i:ℝ) ≤ R^2/2 → u i ≤ K *
        (M * (DampPlateau.factor R (l*Real.sqrt (R^2-i)) l * N / V))^(1/3:ℝ)) →
      (∀ i ∈ s, (i:ℝ) ≤ R^2/2) →
      c * R^2 * Real.exp (-(π*l*R^2/2)) ≤ M * (N/V) := by
  let W := ∑' i, weight i
  have hw : 0 ≤ W := tsum_nonneg weight_nonneg
  have hC : 0 < W*K+1 := by positivity
  refine ⟨(b / (W*K+1))^3,by positivity,?_⟩
  intro s u R l N V M hr hl hn hv hm hu h hi
  have hr' := zero_lt_one.trans_le hr
  let X := Real.exp (π*l*R^2/2) / R^2 * (M * (N/V))
  have hx : 0 ≤ X := by unfold X; positivity
  have hs : b ≤ W * (K * X^(1/3:ℝ)) := by
    refine hu.trans (le_trans (Finset.sum_le_sum fun i hsi =>
      (mul_le_mul_of_nonneg_left (h i hsi (hi i hsi)) (by positivity : 0 ≤ (i:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (decay hl hn hv hm (hi i hsi))
          hK) (by positivity))) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (summable_weight.sum_le_tsum s fun i _ => weight_nonneg i) (by positivity))
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by unfold weight X; ring)
  have h₀ : b / (W*K+1) ≤ X^(1/3:ℝ) := by
    rw [div_le_iff₀ hC]
    linarith only [hs, show 0 ≤ X^(1/3:ℝ) by positivity]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 3
  rw [← Real.rpow_mul_natCast hx] at h₁
  norm_num at h₁
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (sq_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_
  unfold X
  rw [Real.exp_neg]
  field_simp
  ring

end
end SedenionicHopf.SphereSumScalar
