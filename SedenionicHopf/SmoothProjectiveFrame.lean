import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Smooth frames by finite radial products of projectors

A Lipschitz family of idempotent continuous linear maps admits a smooth
nonzero fixed vector field on every bounded ball, provided its range at
the origin contains a nonzero vector.  The construction is the literal
finite product of the projectors at equally spaced points of each radial
segment.  It needs no differential-equation or parallel-transport theorem.
-/

namespace SedenionicHopf.SmoothProjectiveFrame

open Set
open scoped ContDiff NNReal

noncomputable section

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A projector close to the identity on a particular nonzero vector
cannot annihilate that vector. -/
theorem apply_ne_zero_of_close {A B : E →L[ℝ] E} {v : E}
    (hv : v ≠ 0) (hAv : A v = v) (hclose : ‖B - A‖ < 1) : B v ≠ 0 := by
  intro hBv
  have hbound := (B - A).le_opNorm v
  have hdiff : (B - A) v = -v := by simp [hBv, hAv]
  rw [hdiff, norm_neg] at hbound
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

/-- Apply a finite sequence of actual continuous linear maps, starting
with the supplied vector.  The zeroth map certifies the initial range. -/
def finiteFrame (A : ℕ → V → E →L[ℝ] E) (v₀ : E) : ℕ → V → E
  | 0, _ => v₀
  | k + 1, x => A (k + 1) x (finiteFrame A v₀ k x)

@[simp] theorem finiteFrame_zero (A : ℕ → V → E →L[ℝ] E) (v₀ : E) (x : V) :
    finiteFrame A v₀ 0 x = v₀ := rfl

@[simp] theorem finiteFrame_succ (A : ℕ → V → E →L[ℝ] E) (v₀ : E)
    (k : ℕ) (x : V) :
    finiteFrame A v₀ (k + 1) x = A (k + 1) x (finiteFrame A v₀ k x) := rfl

/-- The finite product takes values in the range of its final projector. -/
theorem finiteFrame_fixed {A : ℕ → V → E →L[ℝ] E} {v₀ : E} {x : V}
    (hbase : A 0 x v₀ = v₀)
    (hid : ∀ k v, A k x (A k x v) = A k x v) (k : ℕ) :
    A k x (finiteFrame A v₀ k x) = finiteFrame A v₀ k x := by
  cases k with
  | zero => exact hbase
  | succ k => exact hid (k + 1) _

/-- Successive projectors at distance less than one preserve
nonvanishing throughout the finite product. -/
theorem finiteFrame_ne_zero {A : ℕ → V → E →L[ℝ] E} {v₀ : E} {x : V}
    (hv₀ : v₀ ≠ 0) (hbase : A 0 x v₀ = v₀)
    (hid : ∀ k v, A k x (A k x v) = A k x v)
    (hclose : ∀ k, ‖A (k + 1) x - A k x‖ < 1) (k : ℕ) :
    finiteFrame A v₀ k x ≠ 0 := by
  induction k with
  | zero => exact hv₀
  | succ k ih =>
      exact apply_ne_zero_of_close ih (finiteFrame_fixed hbase hid k) (hclose k)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finite multiplication of smooth operator fields is smooth. -/
theorem contDiff_finiteFrame {A : ℕ → V → E →L[ℝ] E} {v₀ : E}
    {r : WithTop ℕ∞} (hA : ∀ k, ContDiff ℝ r (A k)) (k : ℕ) :
    ContDiff ℝ r (finiteFrame A v₀ k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih => exact (hA (k + 1)).clm_apply ih

/-- A smooth Lipschitz family of idempotent operators has a smooth
nonzero fixed vector field on any prescribed bounded ball.  The field
itself is defined and smooth on the entire source. -/
theorem exists_smooth_fixed_frame
    {P : V → E →L[ℝ] E} (hP : ContDiff ℝ ∞ P)
    {K : ℝ≥0} (hLip : LipschitzWith K P)
    (hid : ∀ x v, P x (P x v) = P x v)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (hbase : P 0 v₀ = v₀) (B : ℝ) :
    ∃ S : V → E, ContDiff ℝ ∞ S ∧
      (∀ x, P x (S x) = S x) ∧ (∀ x, ‖x‖ ≤ B → S x ≠ 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((K : ℝ) * B) 0)
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hNK : (K : ℝ) * B < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  let A : ℕ → V → E →L[ℝ] E := fun k x => P (((k : ℝ) / N) • x)
  have hA : ∀ k, ContDiff ℝ ∞ (A k) := fun k =>
    hP.comp (contDiff_const.smul contDiff_id)
  have hA0 : ∀ x, A 0 x v₀ = v₀ := by
    intro x
    simpa [A] using hbase
  have hAid : ∀ x k v, A k x (A k x v) = A k x v :=
    fun x k v => hid _ v
  have hAN : ∀ x, A N x = P x := by
    intro x
    simp [A, hNne]
  refine ⟨finiteFrame A v₀ N, contDiff_finiteFrame hA N, ?_, ?_⟩
  · intro x
    rw [← hAN x]
    exact finiteFrame_fixed (hA0 x) (hAid x) N
  · intro x hx
    apply finiteFrame_ne_zero hv₀ (hA0 x) (hAid x) (k := N)
    intro k
    have hstep : ‖(((k + 1 : ℕ) : ℝ) / N) • x - ((k : ℝ) / N) • x‖ =
        ‖x‖ / N := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hcoef : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by
        push_cast
        ring
      rw [hcoef, abs_of_pos (one_div_pos.mpr hNpos)]
      ring
    have hdist := hLip.dist_le_mul ((((k + 1 : ℕ) : ℝ) / N) • x)
      (((k : ℝ) / N) • x)
    rw [dist_eq_norm, dist_eq_norm, hstep] at hdist
    calc
      ‖A (k + 1) x - A k x‖ ≤ (K : ℝ) * (‖x‖ / N) := hdist
      _ ≤ (K : ℝ) * (B / N) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hNpos.le) K.coe_nonneg
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one hNpos]
        exact hNK

end
end SedenionicHopf.SmoothProjectiveFrame
