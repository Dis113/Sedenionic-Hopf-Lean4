import SedenionicHopf.BargmannInput
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The dyadic damped test in Lemma 20.18

The first `2 ^ m` indices form one ordered sector, including any padding.
Blocks at level `j` have length `2 ^ j`. Each internal node contributes
one jump from the first index of its left child to that of its right child.
-/

namespace SedenionicHopf.OuterTree

open Finset

noncomputable section

def block (a : ℕ → ℂ) (j k : ℕ) : ℂ :=
  ∑ i ∈ range (2 ^ j), a (k * 2 ^ j + i)

def jump (w : ℕ → ℂ) (j k : ℕ) : ℂ :=
  w ((2 * k + 1) * 2 ^ j) - w (2 * k * 2 ^ j)

def Fsq (m : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ j ∈ range (m + 1), ∑ k ∈ range (2 ^ (m - j)), ‖block a j k‖ ^ 2

def Ssq (m : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑ j ∈ range m, ∑ k ∈ range (2 ^ (m - (j + 1))), ‖jump w j k‖ ^ 2

theorem Fsq_nonneg (m : ℕ) (a : ℕ → ℂ) : 0 ≤ Fsq m a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem Ssq_nonneg (m : ℕ) (w : ℕ → ℂ) : 0 ≤ Ssq m w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_Fsq (m : ℕ) {X : Type*} [MeasurableSpace X] (a : ℕ → X → ℂ)
    (ha : ∀ i, Measurable (a i)) : Measurable fun x => Fsq m (fun i => a i x) := by
  unfold Fsq block
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
  exact (Finset.measurable_sum _ fun i _ => ha (k * 2 ^ j + i)).norm.pow_const 2

theorem measurable_Ssq (m : ℕ) {X : Type*} [MeasurableSpace X] (w : ℕ → X → ℂ)
    (hw : ∀ i, Measurable (w i)) : Measurable fun x => Ssq m (fun i => w i x) := by
  unfold Ssq jump
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
  exact ((hw _).sub (hw _)).norm.pow_const 2

theorem width {j m : ℕ} (hj : j < m) : 2 ^ (m - j) = 2 * 2 ^ (m - (j + 1)) := by
  rw [show m - j = m - (j + 1) + 1 by omega, pow_succ']

theorem child_mem {j m k : ℕ} (hj : j < m) (hk : k ∈ range (2 ^ (m - (j + 1)))) :
    2 * k * 2 ^ j ∈ range (2 ^ m) ∧ (2 * k + 1) * 2 ^ j ∈ range (2 ^ m) := by
  have h : 2 * k + 1 < 2 ^ (m - j) := by
    rw [width hj]
    have := mem_range.mp hk
    omega
  have aux (r : ℕ) (hr : r < 2 ^ (m - j)) : r * 2 ^ j ∈ range (2 ^ m) := by
    have h' := Nat.mul_lt_mul_of_pos_right hr (show 0 < 2 ^ j by positivity)
    rw [← pow_add, Nat.sub_add_cancel hj.le] at h'
    exact mem_range.mpr h'
  exact ⟨aux _ (by omega), aux _ h⟩

private theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ k ∈ range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem block_succ (a : ℕ → ℂ) (j k : ℕ) :
    block a (j + 1) k = block a j (2 * k) + block a j (2 * k + 1) := by
  unfold block
  rw [pow_succ, mul_two, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> congr 1 <;> ring

private def level (m : ℕ) (a D : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range (2 ^ (m - j)), block a j k * D (k * 2 ^ j)

private theorem level_sub (m : ℕ) (a D : ℕ → ℂ) {j : ℕ} (hj : j < m) :
    level m a D j - level m a D (j + 1) =
      ∑ k ∈ range (2 ^ (m - (j + 1))), block a j (2 * k + 1) * jump D j k := by
  unfold level
  rw [width hj, sum_pairs, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [block_succ, jump, show k * 2 ^ (j + 1) = 2 * k * 2 ^ j by ring]
  ring

/-- Exact telescoping for arbitrary complex coefficients and multipliers. -/
theorem telescope (m : ℕ) (a D : ℕ → ℂ) :
    (∑ i ∈ range (2 ^ m), a i * D i) =
      (∑ i ∈ range (2 ^ m), a i) * D 0 +
        ∑ j ∈ range m, ∑ k ∈ range (2 ^ (m - (j + 1))),
          block a j (2 * k + 1) * jump D j k := by
  have h := sum_range_sub' (level m a D) m
  rw [sum_congr rfl (fun j hj => level_sub m a D (mem_range.mp hj))] at h
  rw [h]
  simp [level, block]

private theorem right_le (m : ℕ) (a : ℕ → ℂ) :
    (∑ j ∈ range m, ∑ k ∈ range (2 ^ (m - (j + 1))),
      ‖block a j (2 * k + 1)‖ ^ 2) ≤ Fsq m a := by
  unfold Fsq
  rw [sum_range_succ]
  refine le_add_of_le_of_nonneg (sum_le_sum fun j hj => ?_)
    (sum_nonneg fun _ _ => sq_nonneg _)
  rw [width (mem_range.mp hj), sum_pairs]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem cauchy (m : ℕ) (a w : ℕ → ℂ) :
    (∑ j ∈ range m, ∑ k ∈ range (2 ^ (m - (j + 1))),
      ‖block a j (2 * k + 1)‖ * ‖jump w j k‖) ≤ Real.sqrt (Fsq m a) * Real.sqrt (Ssq m w) := by
  refine (sum_le_sum fun j _ => Real.sum_mul_le_sqrt_mul_sqrt _
    (fun k => ‖block a j (2 * k + 1)‖) (fun k => ‖jump w j k‖)).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le (range m)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (right_le m a)) (Real.sqrt_nonneg _)

private theorem scale_re {z : ℂ} {H : ℝ} (hz : z.re = H / 2) : (-2 * z).re = -H := by
  simp [Complex.mul_re, hz]
  ring

/-- The common real part retains the damping factor in every jump. -/
theorem exp_sub {z w : ℂ} {H : ℝ} (hz : z.re = H / 2) (hw : w.re = H / 2) :
    ‖Complex.exp (-2 * z) - Complex.exp (-2 * w)‖ ≤ 2 * Real.exp (-H) * ‖z - w‖ := by
  have hs : Convex ℝ {u : ℂ | u.re ≤ -H} :=
    convex_halfSpace_le Complex.reCLM.isLinear (-H)
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => (Complex.norm_exp u).trans_le (Real.exp_le_exp.mpr hu))
    (show -2 * w ∈ {u : ℂ | u.re ≤ -H} from (scale_re hw).le)
    (show -2 * z ∈ {u : ℂ | u.re ≤ -H} from (scale_re hz).le)
  rw [← mul_sub, norm_mul, norm_neg, Complex.norm_ofNat] at h
  exact h.trans_eq (by ring)

/-- Pointwise damped test in one sector of the angular decomposition. -/
theorem damped (m : ℕ) (a w : ℕ → ℂ) (H : ℝ)
    (hw : ∀ i ∈ range (2 ^ m), (w i).re = H / 2) :
    ‖∑ i ∈ range (2 ^ m), a i * Complex.exp (-2 * w i)‖ ≤
      Real.exp (-H) * (‖∑ i ∈ range (2 ^ m), a i‖ +
        2 * Real.sqrt (Fsq m a) * Real.sqrt (Ssq m w)) := by
  let D (i : ℕ) := Complex.exp (-2 * w i)
  have hD : ‖D 0‖ = Real.exp (-H) := by
    rw [show D 0 = _ from rfl, Complex.norm_exp, scale_re (hw 0 (by simp))]
  have hjump (j : ℕ) (hj : j ∈ range m) (k : ℕ) (hk : k ∈ range (2 ^ (m - (j + 1)))) :
      ‖jump D j k‖ ≤ 2 * Real.exp (-H) * ‖jump w j k‖ := by
    obtain ⟨hl, hr⟩ := child_mem (mem_range.mp hj) hk
    exact exp_sub (hw _ hr) (hw _ hl)
  change ‖∑ i ∈ range (2 ^ m), a i * D i‖ ≤ _
  rw [telescope]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hD, mul_add, mul_comm _ (Real.exp (-H))]
  refine add_le_add le_rfl ?_
  have h := mul_le_mul_of_nonneg_left (cauchy m a w)
    (show 0 ≤ 2 * Real.exp (-H) by positivity)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hjump j hj k hk) (norm_nonneg _)

end

end SedenionicHopf.OuterTree
