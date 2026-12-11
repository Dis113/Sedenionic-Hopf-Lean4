import SedenionicHopf.SpherePacking

/-!
# Crossing multiplicity in the spherical tree of Theorem 20.19

An open half-space jump forces the child representative into an equatorial
band. Count inside each separation class and add the multiplicities.
The endpoint with zero inner product is on the closed side of the cut.
-/

namespace SedenionicHopf.SphereCrossing

open EuclideanWirtinger Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {ι β : Type}
local notation "E" => Source n

/-- The near-equator test uses only the length of the edge. -/
theorem band {ξ u v : E} (hξ : ξ ≠ 0)
    (hj : ¬ (0 < ⟪ξ, u⟫ ↔ 0 < ⟪ξ, v⟫)) :
    |⟪‖ξ‖⁻¹ • ξ, u⟫| ≤ ‖u - v‖ := by
  have hp := norm_pos_iff.mpr hξ
  have hc : |⟪ξ, u⟫| ≤ |⟪ξ, u - v⟫| := by
    rw [inner_sub_right]
    by_cases hu : 0 < ⟪ξ, u⟫
    · have hv : ⟪ξ, v⟫ ≤ 0 := le_of_not_gt fun h => hj (iff_of_true hu h)
      rw [abs_of_pos hu]
      exact le_trans (by linarith only [hv] : ⟪ξ, u⟫ ≤ ⟪ξ, u⟫ - ⟪ξ, v⟫) (le_abs_self _)
    · have hv : 0 < ⟪ξ, v⟫ := by
        by_contra h
        exact hj (iff_of_false hu h)
      rw [abs_of_nonpos (le_of_not_gt hu)]
      exact le_trans (by linarith only [hv] : -⟪ξ, u⟫ ≤ -(⟪ξ, u⟫ - ⟪ξ, v⟫)) (neg_le_abs _)
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact hc.trans (abs_real_inner_le_norm _ _)

/-- One constant for all frequencies, all radii up to one and all finite
edge families with the same number of separation classes. -/
theorem count [Fintype β] (hn : 2 ≤ n) {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (hr1 : r ≤ 1) {s : Finset ι} {u v : ι → E}
    (hunit : ∀ i ∈ s, ‖u i‖ = 1)
    (hclose : ∀ i ∈ s, ‖u i - v i‖ ≤ K * r)
    (c : ι → β)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → r ≤ ‖u i - u j‖)
    (ξ : E) (hξ : ξ ≠ 0) :
    ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) ≤
      (Fintype.card β : ℝ) * (12^(2*n) * (4+4*K)^(2*n) * (1/r)^(2*n-2)) := by
  classical
  let t := s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)
  have ht : t ⊆ s := filter_subset _ _
  have hnorm : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ ‖ξ‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  calc
    (t.card : ℝ) = ∑ i ∈ t, ∑ b : β, if c i = b then (1:ℝ) else 0 := by simp
    _ = ∑ b : β, ∑ i ∈ t, if c i = b then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _b : β, 12^(2*n) * (4+4*K)^(2*n) * (1/r)^(2*n-2) := by
      apply sum_le_sum
      intro b _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      apply SpherePacking.band_count (θ := u) hn hK hr hr1 hnorm
      · exact fun i hi => hunit i (ht (mem_filter.mp hi).1)
      · intro i hi j hj hij
        obtain ⟨hi, hi'⟩ := mem_filter.mp hi
        obtain ⟨hj, hj'⟩ := mem_filter.mp hj
        exact hsep i (ht hi) j (ht hj) hij (hi'.trans hj'.symm)
      · intro i hi
        obtain ⟨hi, hj⟩ := mem_filter.mp (mem_filter.mp hi).1
        exact (band hξ hj).trans (hclose i hi)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end SedenionicHopf.SphereCrossing
