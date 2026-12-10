import SedenionicHopf.Chapter20MeanDeficit
import Mathlib.Data.Complex.FiniteDimensional

/-!
# From the normalized mean to a small total error in Lemma 20.8

At radius `20 √n Q²`, the real volume contributes a polynomial factor
of degree `4n`. Exponential decay absorbs this and the initial polynomial
loss uniformly over all error fields satisfying the mean estimate.
-/

namespace SedenionicHopf.LocalMetricScale

open MeasureTheory Metric Filter EuclideanWirtinger
open scoped Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The denominator of the local mean is strictly positive. -/
theorem volume_pos {n : ℕ} [NeZero n] {Q : ℝ} (hQ : 2 ≤ Q) :
    0 < volume.real (ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hQ' : 0 < Q := by linarith
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : Source n) (by positivity)).ne'
    measure_ball_lt_top.ne

/-- An exponentially small normalized mean implies a small total integral on
the expanding domain, with a single threshold for all admissible fields. -/
theorem small_integral (n : ℕ) [NeZero n] {A B δ : ℝ}
    (hA : 1 ≤ A) (hB : 0 < B) (hδ : 0 < δ) (p : ℕ) :
    ∀ᶠ Q : ℝ in atTop, 2 ≤ Q ∧ ∀ g : Source n → ℝ,
      let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      (∫ x in U, g x) / volume.real U ≤ n * (A * Q ^ p * Real.exp (-B * Q)) →
        (∫ x in U, g x) ≤ δ := by
  let H := 20 * Real.sqrt (n : ℝ)
  let V := volume.real (closedBall (0 : Source n) 1)
  let C := n * A * H ^ (2 * n) * V
  have ht : Tendsto (fun Q : ℝ => C * (Q ^ (p + 4 * n) * Real.exp (-B * Q)))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p + 4 * n : ℕ) : ℝ) B hB).const_mul C
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  filter_upwards [eventually_ge_atTop (2 : ℝ), ht.eventually (gt_mem_nhds hδ)] with Q hQ he
  refine ⟨hQ, ?_⟩
  intro g U hmean
  have hQ' : 0 < Q := by linarith
  have hA' : 0 < A := by linarith
  have hv : volume.real U ≤ (H * Q ^ 2) ^ (2 * n) * V := by
    apply (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne).trans_eq
    rw [Measure.addHaar_real_closedBall' _ _ (by positivity), hdim]
  apply ((div_le_iff₀ (volume_pos (n := n) hQ)).mp hmean).trans
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
  refine le_trans (le_of_eq ?_) he.le
  dsimp only [C]
  rw [mul_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by omega, pow_add]
  ring

end
end SedenionicHopf.LocalMetricScale
