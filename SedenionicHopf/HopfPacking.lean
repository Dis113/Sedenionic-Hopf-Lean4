import SedenionicHopf.BargmannInput
import SedenionicHopf.BallAverages

/-!
# Packing on a sphere for Theorem 20.19

Stack each center along its ray at integer increments. The expanded
family still has fixed separation, and occupies a ball of comparable
radius. Dividing the ambient volume bound by the number of layers
saves one power of the radius, even in a ball far from the origin.
-/

namespace SedenionicHopf.HopfPacking

open MeasureTheory Metric Finset Module BallAverages EuclideanWirtinger

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι : Type} {s : Finset ι} {R r t : ℝ}

private theorem ambient (ht : 0 ≤ t) (x : E) (y : ι → E)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2 ≤ ‖y i - y j‖)
    (hx : ∀ i ∈ s, ‖x - y i‖ ≤ 2*t+1) :
    (s.card : ℝ) ≤ 12 ^ finrank ℝ E * (1+t) ^ finrank ℝ E := by
  borelize E
  have hd : Set.PairwiseDisjoint (s : Set ι) (fun i => ball (y i) (1/4)) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact le_trans (by norm_num : (1:ℝ)/4+1/4 ≤ 1/2) (hsep i hi j hj hij)
  have hb : (⋃ i ∈ s, ball (y i) (1/4)) ⊆ ball x (3*(1+t)) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_comm, dist_eq_norm]
    linarith only [hx i hi,ht]
  have hu := measureReal_mono (μ := volume) hb measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),
    volume_real_ball_eq x (by positivity : 0 ≤ 3*(1+t))] at hu
  simp only [volume_real_ball_eq _ (by norm_num : (0:ℝ) ≤ 1/4),
    sum_const,nsmul_eq_mul,← mul_assoc] at hu
  have h := (mul_le_mul_right (volume_real_ball_pos (0 : E) zero_lt_one)).mp hu
  apply (mul_le_mul_right (by positivity : 0 < ((1:ℝ)/4)^finrank ℝ E)).mp
  refine h.trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem radial {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr : 0 ≤ r) {k l : ℕ} (hkl : k < l) :
    1/2 ≤ ‖(r+(k:ℝ)) • u - (r+(l:ℝ)) • v‖ := by
  have h := norm_sub_norm_le ((r+(l:ℝ)) • v) ((r+(k:ℝ)) • u)
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ r+(l:ℝ)),
      norm_smul_of_nonneg (by positivity : 0 ≤ r+(k:ℝ)),
      hv,hu,norm_sub_rev] at h
  have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l from hkl)
  linarith only [h,h']

/-- A local bound with the sphere dimension in the exponent. The
observation ball has arbitrary center and radius, including zero. -/
theorem sphere_count {θ : ι → E} (hR : 1 ≤ R) (hr : R/2 ≤ r) (ht : 0 ≤ t) (x : E)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    (hx : ∀ i ∈ s, ‖x - r • θ i‖ ≤ t) :
    (s.card : ℝ) ≤ 12 ^ finrank ℝ E * (1+t) ^ (finrank ℝ E - 1) := by
  let N := ⌈1+t⌉₊
  let y (p : ι × ℕ) := (r+(p.2:ℝ)) • θ p.1
  have hR' := zero_lt_one.trans_le hR
  have hr' : 0 ≤ r := by linarith
  have hsep' : ∀ p ∈ s ×ˢ range N, ∀ q ∈ s ×ˢ range N, p ≠ q → 1/2 ≤ ‖y p - y q‖ := by
    rintro ⟨i,k⟩ hp ⟨j,l⟩ hq hpq
    obtain ⟨hi,_⟩ := mem_product.mp hp
    obtain ⟨hj,_⟩ := mem_product.mp hq
    rcases lt_trichotomy k l with h|rfl|h
    · exact radial (hθ i hi) (hθ j hj) hr' h
    · have hij : i ≠ j := fun e => hpq (by rw [e])
      simp only [y, ← smul_sub, norm_smul_of_nonneg (by positivity : 0 ≤ r+(k:ℝ))]
      calc
        (1:ℝ)/2 = (R/2)*(1/R) := by field_simp
        _ ≤ _ := mul_le_mul (by linarith) (hsep i hi j hj hij) (by positivity) (by positivity)
    · rw [norm_sub_rev]
      exact radial (hθ j hj) (hθ i hi) hr' h
  have hx' : ∀ p ∈ s ×ˢ range N, ‖x - y p‖ ≤ 2*t+1 := by
    rintro ⟨i,k⟩ hp
    obtain ⟨hi,hk⟩ := mem_product.mp hp
    have hk' : (k:ℝ) < 1+t := Nat.lt_ceil.mp (mem_range.mp hk)
    refine (norm_sub_le_norm_sub_add_norm_sub x (r • θ i) _).trans ?_
    simp only [y,← sub_smul,show r - (r + (k:ℝ)) = -(k:ℝ) by ring,norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),hθ i hi]
    linarith only [hx i hi,hk']
  have h := ambient ht x y hsep' hx'
  rw [card_product,card_range,Nat.cast_mul] at h
  apply (mul_le_mul_right (by positivity : 0 < 1+t)).mp
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (show 1 ≤ finrank ℝ E from finrank_pos)]
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil (1+t)) (Nat.cast_nonneg _)).trans h

/-- The local counting bound for the complex source, uniform in the net. -/
theorem local_count {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r t : ℝ} {s : Finset ι} {θ : ι → Source n},
    1 ≤ R → R/2 ≤ r → 0 ≤ t → ∀ x : Source n,
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
    (∀ i ∈ s, ‖x - r • θ i‖ ≤ t) → (s.card : ℝ) ≤ K * (1+t)^(2*n-1) := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨12^(2*n),by positivity,?_⟩
  intro ι R r t s θ hR hr ht x hθ hsep hx
  simpa only [BargmannInput.dim] using sphere_count hR hr ht x hθ hsep hx

end SedenionicHopf.HopfPacking
