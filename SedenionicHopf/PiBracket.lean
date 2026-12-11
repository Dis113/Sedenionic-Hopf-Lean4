import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# A rational enclosure of π for Corollary 20.21a

Machin's formula combines alternating bounds with 112 and 113 terms.
Rounding each unsigned term down at scale 10^160 loses less than one
unit per term before rescaling. Two natural-number comparisons verify
the final enclosure in the kernel.
-/

namespace SedenionicHopf.PiBracket

open Filter Finset
open scoped Real Topology
noncomputable section

/-- With r = 1 this sums the positive terms and with r = 3 the unsigned
negative terms, rounded down at the common scale D. -/
private def total (q D r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total q D r n + D/((4*n+r)*q^(4*n+r))

private def term (q i : ℕ) : ℝ := 1 / (((2*i+1)*q^(2*i+1):ℕ) : ℝ)

variable {q : ℕ}

private theorem ant (hq : 1 < q) : Antitone (term q) := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · have : 0 < q := by omega
    positivity
  · exact_mod_cast Nat.mul_le_mul (by omega : 2*i+1 ≤ 2*j+1)
      (Nat.pow_le_pow_right (show 0 < q by omega) (by omega : 2*i+1 ≤ 2*j+1))

private theorem series (hq : 1 < q) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, (-1)^i * term q i) atTop
      (𝓝 (Real.arctan (q:ℝ)⁻¹)) := by
  have hh : 1 < (q:ℝ) := by exact_mod_cast hq
  have h : ‖(q:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hh
  have he (i : ℕ) : (-1 : ℝ)^i * term q i =
      (-1)^i * (q:ℝ)⁻¹ ^ (2*i+1) / ↑(2*i+1) := by
    simp only [term, inv_pow, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv, one_mul]
    ring
  simp_rw [he]
  exact (Real.hasSum_arctan h).tendsto_sum_nat

private theorem term_scaled (hq : 1 < q) (D i : ℕ) :
    ((D/((2*i+1)*q^(2*i+1)):ℕ):ℝ) ≤ D * term q i ∧
    D * term q i ≤ ((D/((2*i+1)*q^(2*i+1)):ℕ):ℝ) + 1 := by
  let a := (2*i+1)*q^(2*i+1)
  have hq' : 0 < q := by omega
  have ha : 0 < a := by unfold a; positivity
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  change ((D/a:ℕ):ℝ) ≤ D * (1 / (a:ℝ)) ∧ D * (1/(a:ℝ)) ≤ ((D/a:ℕ):ℝ) + 1
  rw [← mul_div_assoc, mul_one, le_div_iff₀ ha', div_le_iff₀ ha', mul_comm _ (a:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le D a
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ D ha).le

private theorem even_bound (hq : 1 < q) (D n : ℕ) :
    |D * (∑ i ∈ range (2*n), (-1)^i * term q i) -
      ((total q D 1 n : ℝ) - total q D 3 n)| ≤ n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,
      pow_succ, show (-1:ℝ)^(2*n) = 1 by simp, total, total, Nat.cast_add, Nat.cast_add,
      Nat.cast_succ, abs_le]
    have he := term_scaled hq D (2*n)
    have ho := term_scaled hq D (2*n+1)
    rw [show 2*(2*n)+1 = 4*n+1 by omega] at he
    rw [show 2*(2*n+1)+1 = 4*n+3 by omega] at ho
    rw [abs_le] at ih
    constructor <;> linarith only [ih.1,ih.2,he.1,he.2,ho.1,ho.2]
private theorem arctan_bounds (hq : 1 < q) (D n : ℕ) :
    (total q D 1 n : ℝ) - total q D 3 n - n ≤ D * Real.arctan (q:ℝ)⁻¹ ∧
    D * Real.arctan (q:ℝ)⁻¹ ≤ (total q D 1 (n+1) : ℝ) - total q D 3 n + (n+1:ℕ) := by
  have h := abs_le.mp (even_bound hq D n)
  have hd : 0 ≤ (D:ℝ) := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Antitone.alternating_series_le_tendsto (series hq) (ant hq) n) hd)
    linarith only [h.1]
  · refine le_trans (mul_le_mul_of_nonneg_left
      (Antitone.tendsto_le_alternating_series (series hq) (ant hq) n) hd) ?_
    rw [sum_range_succ,show (-1:ℝ)^(2*n) = 1 by simp, total, Nat.cast_add, Nat.cast_succ]
    have he := term_scaled hq D (2*n)
    rw [show 2*(2*n)+1 = 4*n+1 by omega] at he
    linarith only [h.2,he.2]

private theorem scaled {D n A B : ℕ}
    (low : A + 16 * total 5 D 3 n + 16 * n + 4 * total 239 D 1 (n+1) + 4 * (n+1)
        < 16 * total 5 D 1 n + 4 * total 239 D 3 n)
    (high : 16 * total 5 D 1 (n+1) + 16 * (n+1) + 4 * total 239 D 3 n + 4 * n
        < B + 16 * total 5 D 3 n + 4 * total 239 D 1 n) :
    (A:ℝ) < D * π ∧ D * π < B := by
  have hs := arctan_bounds (q:=5) (by decide) D n
  have hb := arctan_bounds (q:=239) (by decide) D n
  rw [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at hs hb
  have hmach := congrArg (fun x : ℝ => (D:ℝ)*x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have lo : (A:ℝ) + 16 * total 5 D 3 n + 16 * n + 4 * total 239 D 1 (n+1) + 4 * (n+1:ℝ)
        < 16 * (total 5 D 1 n:ℝ) + 4 * (total 239 D 3 n:ℝ) := by exact_mod_cast low
  have hi : 16 * (total 5 D 1 (n+1):ℝ) + 16 * (n+1:ℝ) + 4 * total 239 D 3 n + 4 * n
        < (B:ℝ) + 16 * total 5 D 3 n + 4 * total 239 D 1 n := by exact_mod_cast high
  exact ⟨by linarith only [hs.1,hb.2,hmach,lo], by linarith only [hs.2,hb.1,hmach,hi]⟩

/-- The first 135 digits after the decimal point, scaled by 10^135. -/
def N : ℕ :=
  3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647093844609550582

set_option maxRecDepth 2500 in
theorem bounds : (N:ℝ) / 10^135 ≤ Real.pi ∧ Real.pi ≤ ((N+1:ℕ):ℝ) / 10^135 := by
  have h := scaled (D:=10^160) (n:=56) (A:=N*10^25) (B:=(N+1)*10^25)
    (by decide +kernel) (by decide +kernel)
  push_cast at h ⊢
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end
end SedenionicHopf.PiBracket
