import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Exponential rates and threshold indices for Corollary 20.20

The logarithm of the error fixes the scale of the first dimension
where the requested tolerance is attained. The threshold is taken over
positive integers only, allowing plateaux in the error sequence.
-/

namespace SedenionicHopf.MomentInverseBase

open Filter
open scoped Topology

variable {s : ℕ → ℝ} {b A G : ℝ}

/-- The positive logarithmic accuracy tends to infinity at the right of zero. -/
theorem accuracy :
    Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem small (hb : 0 < b) (hA : 0 ≤ A) (hG : 0 ≤ G) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧ 1 ≤ Real.log d ∧
      Real.log d + (A + G * Real.log (Real.log d)) ≤ b / 2 * d := by
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let K := 1 + A + G
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1 : ℝ)),
    ht.eventually (Real.isLittleO_log_id_atTop.def (by positivity : 0 < b / 2 / K))]
      with d hd hl he
  change 1 ≤ Real.log d at hl
  have hl' := zero_lt_one.trans_le hl
  change ‖Real.log (d : ℝ)‖ ≤ b / 2 / K * ‖(d : ℝ)‖ at he
  rw [Real.norm_of_nonneg hl'.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  refine ⟨hd, hl, ?_⟩
  calc
    _ ≤ K * Real.log d := by
      unfold K
      have hg : Real.log (Real.log d) ≤ Real.log d :=
        (Real.log_le_sub_one_of_pos hl').trans (sub_le_self _ zero_le_one)
      linarith only [mul_le_mul_of_nonneg_left hg hG, mul_le_mul_of_nonneg_left hl hA]
    _ ≤ K * (b / 2 / K * d) := mul_le_mul_of_nonneg_left he hK.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']

/-- Linear lower and upper bounds can be used at two consecutive dimensions. -/
theorem coarse (hb : 0 < b) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (he : ∀ᶠ d : ℕ in atTop,
      |-Real.log (s d) - (b * d - Real.log d)| ≤ A + G * Real.log (Real.log d)) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧ 1 ≤ Real.log d ∧
      b / 2 * d ≤ -Real.log (s d) ∧ -Real.log (s d) ≤ 2 * b * d := by
  filter_upwards [small hb hA hG, he] with d hd he'
  obtain ⟨hd, hl, hu⟩ := hd
  obtain ⟨h₁, h₂⟩ := abs_le.mp he'
  have hbd := mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) d)
  exact ⟨hd, hl, by linarith, by linarith⟩

/-- A linearly growing negative logarithm eventually beats any positive threshold. -/
theorem least (hb : 0 < b) (hs : ∀ᶠ d : ℕ in atTop, 0 < s d)
    (hc : ∀ᶠ d : ℕ in atTop, b / 2 * d ≤ -Real.log (s d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ s k ≤ ε} d := by
  classical
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : ∃ k : ℕ, 1 ≤ k ∧ s k ≤ ε := by
    obtain ⟨k, hk, hp, hu, hv⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (hs.and (hc.and (ht.eventually (eventually_ge_atTop (-Real.log ε / (b / 2))))))).exists
    refine ⟨k, hk, (Real.log_le_log_iff hp hε).mp ?_⟩
    have hq : -Real.log ε ≤ (k : ℝ) * (b / 2) := (div_le_iff₀ (by positivity)).mp hv
    linarith
  exact ⟨Nat.find h, Nat.find_spec h, fun _ h' => Nat.find_min' h h'⟩

end SedenionicHopf.MomentInverseBase
