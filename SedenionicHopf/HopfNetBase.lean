import SedenionicHopf.EuclideanWirtinger

/-!
# Separated representatives of Hopf circles

A maximal family for a symmetric separation relation exists by a finite
cover of the unit sphere. We apply this both to chords and to the
relation that every pair of representatives on two orbits is separated.
-/

namespace SedenionicHopf.HopfNetBase

open Metric EuclideanWirtinger

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E] {R : ℝ}

private theorem bound (hR : 0 < R) :
    ∃ N : ℕ, ∀ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/R ≤ ‖x-y‖) → s.card ≤ N := by
  classical
  obtain ⟨t, _, ht⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun w => ball w (1/R/2)) (fun _ _ => ball_mem_nhds _ (by positivity))
  refine ⟨t.card, ?_⟩
  intro s hs hsep
  have h : ∀ x ∈ s, ∃ w ∈ t, x ∈ ball w (1/R/2) := by
    intro x hx
    obtain ⟨w,hw,hb⟩ := Set.mem_iUnion₂.mp (ht (mem_sphere_zero_iff_norm.mpr (hs x hx)))
    exact ⟨w,hw,hb⟩
  choose! f hf hf' using h
  refine Finset.card_le_card_of_injOn f hf ?_
  intro x hx y hy he
  refine Classical.byContradiction (fun hxy => ?_)
  have ha := mem_ball.mp (hf' x hx)
  have hb := mem_ball.mp (hf' y hy)
  rw [he] at ha
  rw [dist_comm] at hb
  have hd := dist_triangle x (f y) y
  rw [dist_eq_norm x y] at hd
  linarith only [ha,hb,hd,hsep x hx y hy hxy]

/-- Maximality supplies a witness where the separation relation fails. -/
theorem maximal (hR : 0 < R) (p : E → E → Prop)
    (hsym : ∀ x y, p x y → p y x) (hsep : ∀ x y, p x y → 1/R ≤ ‖x-y‖) :
    ∃ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → p x y) ∧
      ∀ u : E, ‖u‖ = 1 → ∃ x ∈ s, ¬p u x := by
  classical
  obtain ⟨N,hN⟩ := bound (E := E) hR
  let S : Set ℕ := {n | ∃ s : Finset E, s.card = n ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → p x y}
  have he : S.Nonempty := ⟨0, ∅, by simp⟩
  have hb : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro n ⟨s,rfl,hs,ht⟩
    exact hN s hs (fun x hx y hy hxy => hsep x y (ht x hx y hy hxy))
  obtain ⟨s,hs,hu,ht⟩ := Nat.sSup_mem he hb
  refine ⟨s,hu,ht,?_⟩
  intro u h
  by_contra! hn
  have hx : u ∉ s := fun hi => not_le.mpr (show 0 < 1/R by positivity)
    (by simpa using hsep u u (hn u hi))
  have hm : (insert u s).card ∈ S := by
    refine ⟨insert u s,rfl,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact h
      · exact hu i hi
    · intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hk with rfl|hk'
      · exact (hik rfl).elim
      · exact hn _ hk'
      · exact hsym _ _ (hn _ hi')
      · exact ht i hi' k hk' hik
  have hle := le_csSup hb hm
  rw [Finset.card_insert_of_not_mem hx,hs] at hle
  exact Nat.not_succ_le_self _ hle

/-- Simultaneous rotation by a unit scalar preserves chord length. -/
theorem rotate {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (x y : F) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z • x - y‖ = ‖x - z⁻¹ • y‖ := by
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  calc
    _ = ‖z • (x - z⁻¹ • y)‖ := by rw [smul_sub,smul_inv_smul₀ hz']
    _ = _ := by rw [norm_smul,hz,one_mul]

/-- A maximal collection of Hopf circles, with separation independent
of phase and a choice of phase for the covering estimate. -/
theorem circles (n : ℕ) (hR : 0 < R) :
    ∃ s : Finset (Source n), (∀ x ∈ s, ‖x‖ = 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ z : ℂ, ‖z‖ = 1 → 1/R ≤ ‖x - z • y‖) ∧
      ∀ u : Source n, ‖u‖ = 1 → ∃ x ∈ s, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖u - z • x‖ ≤ 1/R := by
  let p (x y : Source n) := ∀ z : ℂ, ‖z‖ = 1 → 1/R ≤ ‖x - z • y‖
  have hsym : ∀ x y, p x y → p y x := by
    intro x y h z hz
    rw [norm_sub_rev,rotate x y hz]
    exact h z⁻¹ (by rw [norm_inv,hz,inv_one])
  obtain ⟨s,hu,hs,hc⟩ := maximal hR p hsym (fun x y h => by simpa using h 1 (norm_one))
  refine ⟨s,hu,hs,?_⟩
  intro u h
  obtain ⟨x,hx,hn⟩ := hc u h
  unfold p at hn
  push_neg at hn
  obtain ⟨z,hz,ht⟩ := hn
  exact ⟨x,hx,z,hz,ht.le⟩

end SedenionicHopf.HopfNetBase
