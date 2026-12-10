import SedenionicHopf.EuclideanWirtinger
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A fixed smooth cutoff for Gaussian localization

Dilation of one bump gives the prescribed radii T/4 and T/3.
The cutoff turns a smooth function on the open input ball into a
globally smooth function with compact support.
-/

namespace SedenionicHopf.GaussianCutoff

open Metric Set Filter EuclideanWirtinger
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}

private def bump (n : ℕ) : ContDiffBump (0 : Source n) :=
  ⟨1/4, 1/3, by norm_num, by norm_num⟩

/-- A smooth dilation of a single, scale-independent cutoff. -/
def theta (T : ℝ) (x : Source n) : ℝ := bump n (T⁻¹ • x)

theorem theta_nonneg (T : ℝ) (x : Source n) : 0 ≤ theta T x := (bump n).nonneg

theorem theta_le_one (T : ℝ) (x : Source n) : theta T x ≤ 1 := (bump n).le_one

theorem theta_eq_one {T : ℝ} (hT : 0 < T) {x : Source n} (hx : x ∈ ball (0 : Source n) (T/4)) :
    theta T x = 1 := by
  apply (bump n).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  change T⁻¹ * ‖x‖ ≤ 1/4
  rw [inv_mul_le_iff₀ hT]
  linarith [mem_ball_zero_iff.mp hx]

theorem theta_eq_zero {T : ℝ} (hT : 0 < T) {x : Source n} (hx : x ∉ ball (0 : Source n) (T/3)) :
    theta T x = 0 := by
  apply (bump n).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  change 1/3 ≤ T⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hT]
  linarith [le_of_not_gt (mt mem_ball_zero_iff.mpr hx)]

theorem smooth (T : ℝ) : ContDiff ℝ ∞ (theta (n := n) T) :=
  (bump n).contDiff.comp (contDiff_const.smul contDiff_id)

/-- The values of the input outside the open ball need no regularity. -/
theorem smooth_mul {T : ℝ} (hT : 0 < T) {v : Source n → ℝ}
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) :
    ContDiff ℝ ∞ (fun x => theta T x * v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ ball (0 : Source n) T
  · exact (smooth T).contDiffAt.mul (hv.contDiffAt (isOpen_ball.mem_nhds hx))
  · have hclosed : x ∉ closedBall (0 : Source n) (T/3) :=
      fun h => hx (closedBall_subset_ball (by linarith : T/3 < T) h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with y hy
    rw [theta_eq_zero hT (fun h => hy (ball_subset_closedBall h)), zero_mul]

/-- Compact support of the truncated input, even without regularity. -/
theorem compact_mul {T : ℝ} (hT : 0 < T) (v : Source n → ℝ) :
    HasCompactSupport (fun x => theta T x * v x) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) (T/3))
  intro x hx
  rw [theta_eq_zero hT (fun h => hx (ball_subset_closedBall h)), zero_mul]

end
end SedenionicHopf.GaussianCutoff
