import SedenionicHopf.ProjectedCovector

/-!
# Euclidean geometry of the mean-deficit domain in Lemma 20.3
-/

namespace SedenionicHopf.Chapter20MeanGeometry

open Set Metric
open EuclideanWirtinger ProjectedCovector

noncomputable section

/-- Coordinate bounds on the actual Euclidean source imply the usual
`√n` Euclidean-radius bound. -/
theorem norm_le_sqrt_mul_of_mem_closedPolydisk {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : Source n} (hx : x ∈ euclideanClosedPolydisk n R) :
    ‖x‖ ≤ Real.sqrt (n : ℝ) * R := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin n, ‖x j‖ ^ 2) ≤ (n : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : ‖x j‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx j
        exact pow_le_pow_left₀ (norm_nonneg _) hj 2
      _ = (n : ℝ) * R ^ 2 := by simp
  calc
    _ ≤ Real.sqrt ((n : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * R := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hR]

/-- The integration ball radius in the manuscript. -/
def meanRadiusFactor (n : ℕ) : ℝ := 10 * Real.sqrt (n : ℝ)

theorem meanRadiusFactor_pos {n : ℕ} (hn : 0 < n) : 0 < meanRadiusFactor n := by
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

/-- The large closed polydisk used in the proof is contained in the
inner half of the mean-deficit ball. -/
theorem norm_le_half_meanRadius_of_mem_closedPolydisk {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {x : Source n} (hx : x ∈ euclideanClosedPolydisk n (3 * R)) :
    ‖x‖ ≤ (meanRadiusFactor n / 2) * R := by
  have h := norm_le_sqrt_mul_of_mem_closedPolydisk (mul_nonneg (by norm_num) hR) hx
  unfold meanRadiusFactor
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- In particular, the closed polydisk on which the later Gaussian
gauge is estimated lies in that inner ball. -/
theorem norm_le_half_meanRadius_of_mem_two_mul {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {x : Source n} (hx : x ∈ euclideanClosedPolydisk n (2 * R)) :
    ‖x‖ ≤ (meanRadiusFactor n / 2) * R :=
  norm_le_half_meanRadius_of_mem_closedPolydisk hR
    (euclideanClosedPolydisk_mono (by linarith : 2 * R ≤ 3 * R) hx)

end
end SedenionicHopf.Chapter20MeanGeometry
