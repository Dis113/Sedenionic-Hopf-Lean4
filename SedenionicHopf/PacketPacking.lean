import SedenionicHopf.BargmannInput

/-!
# Local multiplicity of uniformly separated packet centers

A fixed ball admits a finite cover by open sets of diameter at most the
separation parameter. Translating the centers into this cover gives a
uniform cardinality bound, including for subsets of a packet family.
-/

namespace SedenionicHopf.PacketPacking

open Metric EuclideanWirtinger

/-- The bound is uniform over the indexing set and the location of the ball. -/
theorem bound {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ {ι : Type} (s : Finset ι) (x : ι → Source 1),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ ‖x i - x j‖) → ∀ y : Source 1,
      ((s.filter fun i => ‖x i - y‖ ≤ M).card : ℝ) ≤ N := by
  classical
  obtain ⟨t, _, ht⟩ := (isCompact_closedBall (0 : Source 1) M).elim_nhds_subcover
    (fun w => ball w (c/2)) (fun _ _ => ball_mem_nhds _ (half_pos hc))
  refine ⟨(t.card : ℝ) + 1, by positivity, ?_⟩
  intro ι s x hsep y
  let u := s.filter fun i => ‖x i - y‖ ≤ M
  have h : ∀ i ∈ u, ∃ w ∈ t, x i - y ∈ ball w (c/2) := by
    intro i hi
    obtain ⟨w,hw,hz⟩ := Set.mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr (Finset.mem_filter.mp hi).2))
    exact ⟨w,hw,hz⟩
  choose! f hf hf' using h
  have hu : u.card ≤ t.card := by
    refine Finset.card_le_card_of_injOn f hf ?_
    intro i hi j hj he
    refine Classical.byContradiction (fun hij => ?_)
    have ha := mem_ball.mp (hf' i hi)
    have hb := mem_ball.mp (hf' j hj)
    rw [he] at ha
    rw [dist_comm] at hb
    have hd := dist_triangle (x i - y) (f j) (x j - y)
    rw [dist_sub_right, dist_eq_norm (x i) (x j)] at hd
    linarith only [ha,hb,hd,hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij]
  exact (Nat.cast_le.mpr hu).trans (le_add_of_nonneg_right zero_le_one)

end SedenionicHopf.PacketPacking
