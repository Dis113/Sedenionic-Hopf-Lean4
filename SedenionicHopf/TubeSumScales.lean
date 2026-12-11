import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dyadic widths in real dimension at least four

The mass at scale H grows like H^(2n-2). The sum of all dyadic
masses is controlled by twice the largest one as soon as n ≥ 2.
-/

namespace SedenionicHopf.TubeSumScales

private theorem sum_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), ((2:ℝ)^k)^p ≤ 2*((2:ℝ)^n)^p := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2*((2:ℝ)^n)^p ≤ ((2:ℝ)^(n+1))^p := by
      rw [pow_succ, mul_pow, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : p ≠ 0)) (by positivity)
    rw [Finset.sum_range_succ, two_mul]
    exact add_le_add (ih.trans h) le_rfl

/-- Cover all admissible widths with a bounded total p-th power. -/
theorem bound {p : ℕ} (hp : 1 ≤ p) {R : ℝ} (hR : 1 ≤ R) :
    ∃ S : Finset ℕ, ∑ k ∈ S, ((2:ℝ)^k)^p ≤ 2*2^p*R^p ∧
      ∀ t : ℝ, 1 ≤ t → t ≤ 2*R → ∃ k ∈ S, (2:ℝ)^k ≤ t ∧ t ≤ 2*2^k := by
  have h : (1:ℝ) < 2 := by norm_num
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (show 1 ≤ 2*R by linarith) h
  refine ⟨Finset.range (n+1), ?_, ?_⟩
  · refine (sum_le hp n).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hn p) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    rw [mul_pow, mul_assoc]
  · intro t ht ht'
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ht h
    refine ⟨k, Finset.mem_range.mpr ?_, hk, ?_⟩
    · by_contra hle
      exact (not_le_of_gt hu) ((pow_le_pow_right₀ h.le (le_of_not_gt hle)).trans (hk.trans ht'))
    · rw [pow_succ, mul_comm] at hk'
      exact hk'.le

end SedenionicHopf.TubeSumScales
