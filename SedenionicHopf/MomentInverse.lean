import SedenionicHopf.MomentInverseBase

/-!
# Inversion at the least admissible integer dimension, Corollary 20.20

Bracket the accuracy U between the negative logarithms at d−1 and d.
Their linear estimates give log d = log U + O(1), so only the
logarithm of log U appears in the error. The argument also yields
the bounded remainder when the original error is bounded.
-/

namespace SedenionicHopf.MomentInverse

open Filter MomentInverseBase
open scoped Topology

noncomputable section

variable {s : ℕ → ℝ} {b A G : ℝ}

private def cost (b A G : ℝ) : ℝ :=
  (b + A + |Real.log (2*b)| + |Real.log (2/b+1)| + G * Real.log 2) / b

private theorem bracket (hb : 0 < b) (hG : 0 ≤ G)
    {U x y : ℝ} (hU : 1 ≤ U) (hlog : 1 ≤ Real.log U)
    (hK : Real.log (2/b+1) ≤ Real.log U)
    (hxy : y = x + 1) (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hxU : b / 2 * x ≤ U) (hyU : U ≤ 2 * b * y)
    (h₁ : b * x - Real.log x - (A + G * Real.log (Real.log x)) ≤ U)
    (h₂ : U ≤ b * y - Real.log y + (A + G * Real.log (Real.log y))) :
    |y - (U + Real.log U) / b| ≤ cost b A G + G / b * Real.log (Real.log U) := by
  have hp := zero_lt_one.trans_le hU
  have hy : 0 < y := by linarith
  have hlo := Real.log_le_log hp hyU
  rw [Real.log_mul (by positivity) hy.ne'] at hlo
  have hu : y ≤ (2 / b + 1) * U := by
    have hu' : x ≤ 2 / b * U := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      linarith
    linarith
  have hup := Real.log_le_log hy hu
  rw [Real.log_mul (by positivity) hp.ne'] at hup
  have hlogx := Real.log_le_log hx (show x ≤ y by linarith)
  have hlogy := (zero_lt_one.trans_le hl).trans_le hlogx
  have hll := Real.log_le_log hlogy (show Real.log y ≤ 2 * Real.log U by linarith)
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hlog).ne'] at hll
  have hly := mul_le_mul_of_nonneg_left hll hG
  have hlx := mul_le_mul_of_nonneg_left
    ((Real.log_le_log (zero_lt_one.trans_le hl) hlogx).trans hll) hG
  apply (mul_le_mul_left hb).mp
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, mul_sub, mul_div_cancel₀ _ hb.ne',
    cost, mul_add b (_ / b), mul_div_cancel₀ _ hb.ne', ← mul_assoc b (G/b),
    mul_div_cancel₀ _ hb.ne']
  have hby : b*y = b*x+b := by rw [hxy,mul_add,mul_one]
  rw [abs_le]
  constructor
  · linarith only [h₂, hlo, hly, hb,
      le_abs_self (Real.log (2*b)), abs_nonneg (Real.log (2/b+1))]
  · linarith only [h₁, hby, hlogx, hup, hlx, le_abs_self (Real.log (2/b+1)),
      abs_nonneg (Real.log (2*b))]

/-- An additive logarithmic loss in dimension transfers with coefficient
G/b, including G = 0. No strict monotonicity or continuity is required. -/
theorem inverse_affine (hb : 0 < b) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hs : Antitone s) (hp : ∀ᶠ d : ℕ in atTop, 0 < s d)
    (he : ∀ᶠ d : ℕ in atTop,
      |-Real.log (s d) - (b * d - Real.log d)| ≤ A + G * Real.log (Real.log d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ s k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / b| ≤ C + G / b * Real.log (Real.log U) := by
  have hc := coarse hb hA hG he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.and (he.and hc))
  have hN' := (hN N le_rfl).1
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < s N :=
    (gt_mem_nhds hN' : Set.Iio (s N) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds
  have hlog := Real.tendsto_log_atTop.comp accuracy
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨cost b A G, by unfold cost; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsmall, accuracy.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (Real.log (2/b+1)))] with ε hε hεN hU hl hK
  intro U
  obtain ⟨d, hd⟩ := least hb hp (hc.mono fun _ h => h.2.2.1) hε
  have hNd : N < d := lt_of_not_ge fun h => not_le.mpr hεN ((hs h).trans hd.1.2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨_, hmerr, hm, hml, hmlow, _⟩ := hN m (by omega)
  obtain ⟨hdp, hderr, _, _, _, hdhigh⟩ := hN (m+1) hNd.le
  have hprev : ε < s m := lt_of_not_ge fun h => (Nat.not_succ_le_self m) (hd.2 ⟨hm,h⟩)
  have hUeq : U = -Real.log ε := by unfold U; rw [one_div, Real.log_inv]
  have hprev' : -Real.log (s m) ≤ U := by
    rw [hUeq]
    exact neg_le_neg (Real.log_le_log hε hprev.le)
  have hnext : U ≤ -Real.log (s (m+1)) := by
    rw [hUeq]
    exact neg_le_neg (Real.log_le_log hdp hd.1.2)
  refine ⟨m+1, hd, bracket hb hG hU hl hK (x := (m:ℝ))
    (by push_cast; rfl) (by exact_mod_cast (show 0 < m from hm)) hml
    (hmlow.trans hprev') (hnext.trans hdhigh) ?_ ?_⟩
  · linarith only [(abs_le.mp hmerr).1, hprev']
  · linarith only [(abs_le.mp hderr).2, hnext]

/-- Inverse dimension law with a double logarithmic error. -/
theorem inverse (hb : 0 < b) (hA : 0 ≤ A)
    (hs : Antitone s) (hp : ∀ᶠ d : ℕ in atTop, 0 < s d)
    (he : ∀ᶠ d : ℕ in atTop,
      |-Real.log (s d) - (b * d - Real.log d)| ≤ A * Real.log (Real.log d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ s k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / b| ≤ C * Real.log (Real.log U) := by
  obtain ⟨C,hC,h⟩ := inverse_affine hb le_rfl hA hs hp (by simpa only [zero_add] using he)
  refine ⟨C + A/b, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp accuracy)
  filter_upwards [h, ht.eventually (eventually_ge_atTop 1)] with ε hε hl
  intro U
  obtain ⟨d, hd, he'⟩ := hε
  refine ⟨d, hd, he'.trans ?_⟩
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hC.le hl) le_rfl

/-- A bounded discrepancy in the direct law gives a bounded inverse remainder. -/
theorem inverse_bounded (hb : 0 < b) (hA : 0 ≤ A)
    (hs : Antitone s) (hp : ∀ᶠ d : ℕ in atTop, 0 < s d)
    (he : ∀ᶠ d : ℕ in atTop, |-Real.log (s d) - (b * d - Real.log d)| ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ s k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / b| ≤ C := by
  simpa only [zero_div, zero_mul, add_zero] using
    inverse_affine hb hA le_rfl hs hp (by simpa only [zero_mul, add_zero] using he)

end
end SedenionicHopf.MomentInverse
