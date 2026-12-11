import SedenionicHopf.WindowSymbol
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two smooth radial cutoffs for equation smoothL133

The multiplier is one on [0.65, 1.1] and has support strictly inside
(0.6, 1.3). A second cutoff allows repeated use of the same smooth
inverse Laplacian symbol on its support.
-/

namespace SedenionicHopf.MeanCutoff

open Metric EuclideanWirtinger Real
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}

/-- Smooth radial multiplier on the fixed annulus. -/
def m (x : Source n) : ℝ :=
  smoothTransition (40 * (‖x‖ ^ 2 - 0.39)) * smoothTransition (5 * (1.5 - ‖x‖ ^ 2))

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (m (n := n)) := by
  have h : ContDiff ℝ ∞ (fun x : Source n => ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (smoothTransition.contDiff.comp (contDiff_const.mul (h.sub contDiff_const))).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub h)))

theorem nonneg (x : Source n) : 0 ≤ m x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem le_one (x : Source n) : m x ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem radial {x y : Source n} (h : ‖x‖ = ‖y‖) : m x = m y := by simp only [m, h]

theorem plateau {x : Source n} (ha : 0.65 ≤ ‖x‖) (hb : ‖x‖ ≤ 1.1) : m x = 1 := by
  unfold m
  rw [smoothTransition.one_of_one_le (by nlinarith : 1 ≤ 40 * (‖x‖ ^ 2 - 0.39)),
    smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x] : 1 ≤ 5 * (1.5 - ‖x‖ ^ 2)),
    mul_one]

private theorem support_sq {x : Source n} (h : m x ≠ 0) : 0.39 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1.5 := by
  constructor
  · by_contra! ha
    exact h (by rw [m, smoothTransition.zero_of_nonpos (by linarith :
      40 * (‖x‖ ^ 2 - 0.39) ≤ 0), zero_mul])
  · by_contra! hb
    exact h (by rw [m, smoothTransition.zero_of_nonpos (by linarith :
      5 * (1.5 - ‖x‖ ^ 2) ≤ 0), mul_zero])

theorem support (n : ℕ) :
    tsupport (m (n := n)) ⊆ {x | 0.6 < ‖x‖ ∧ ‖x‖ < 1.3} := by
  have h : tsupport (m (n := n)) ⊆ {x | ‖x‖ ^ 2 ∈ Set.Icc (0.39 : ℝ) 1.5} :=
    closure_minimal (fun _ hx => support_sq hx)
      (isClosed_Icc.preimage (continuous_norm.pow 2))
  intro x hx
  have ⟨ha,hb⟩ := h hx
  exact ⟨by nlinarith [norm_nonneg x], by nlinarith⟩

theorem compact (n : ℕ) : HasCompactSupport (m (n := n)) := by
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Source n) 1.3)
    (isClosed_tsupport _) (fun x hx => mem_closedBall_zero_iff.mpr ((support n hx).2.le))

private def guardBand (x : Source n) : ℝ :=
  smoothTransition (10 * (‖x‖ ^ 2 - 0.2)) * smoothTransition (2 * (2 - ‖x‖ ^ 2))

/-- Smooth extension of the reciprocal squared norm on the active band. -/
def inverse (x : Source n) : ℝ := guardBand x / ‖x‖ ^ 2

theorem inverse_eq {x : Source n} (hx : m x ≠ 0) : inverse x * ‖x‖ ^ 2 = 1 := by
  obtain ⟨ha,hb⟩ := support_sq hx
  rw [inverse, div_mul_cancel₀ _ (by linarith), guardBand,
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 10 * (‖x‖ ^ 2 - 0.2)),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (2 - ‖x‖ ^ 2)), mul_one]

theorem inverse_smooth (n : ℕ) : ContDiff ℝ ∞ (inverse (n := n)) := by
  have h : ContDiff ℝ ∞ (fun x : Source n => ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hg : ContDiff ℝ ∞ (guardBand (n := n)) :=
    (smoothTransition.contDiff.comp (contDiff_const.mul (h.sub contDiff_const))).mul
      (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub h)))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h.continuous.continuousAt.eventually
      (gt_mem_nhds (show ‖(0 : Source n)‖ ^ 2 < (0.2 : ℝ) by norm_num))] with y hy
    change ‖y‖ ^ 2 < 0.2 at hy
    rw [inverse, guardBand, smoothTransition.zero_of_nonpos
      (by linarith : 10 * (‖y‖ ^ 2 - 0.2) ≤ 0), zero_mul, zero_div]
  · exact hg.contDiffAt.div h.contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

theorem inverse_compact (n : ℕ) : HasCompactSupport (inverse (n := n)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) 2)
  intro x hx
  have hx' := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
  rw [inverse, guardBand, smoothTransition.zero_of_nonpos
    (by nlinarith : 2 * (2 - ‖x‖ ^ 2) ≤ 0), mul_zero, zero_div]

end
end SedenionicHopf.MeanCutoff
