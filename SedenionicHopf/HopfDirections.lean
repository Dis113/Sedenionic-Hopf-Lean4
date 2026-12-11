import SedenionicHopf.HopfNet
import SedenionicHopf.HopfPacking

/-!
# Counting the sampled Hopf circles

Each circle contributes at least R separated phases. The count on the
whole sphere therefore gives a bound of order R^(2n-2) for the number
of circles, with constants independent of R.
-/

namespace SedenionicHopf.HopfDirections

open EuclideanWirtinger Module HopfPacking Finset

variable {n : ℕ} {R : ℝ}

private theorem total {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {ι : Type} {s : Finset ι} {θ : ι → E}
    (hR : 1 ≤ R) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) :
    (s.card : ℝ) ≤ 12 ^ finrank ℝ E * 2 ^ (finrank ℝ E - 1) * R ^ (finrank ℝ E - 1) := by
  have hR' := zero_le_one.trans hR
  have hx : ∀ i ∈ s, ‖(0:E) - R • θ i‖ ≤ R := by
    intro i hi
    rw [zero_sub,norm_neg,norm_smul_of_nonneg hR',hθ _ hi,mul_one]
  refine (sphere_count hR (by linarith : R/2 ≤ R) hR' 0 hθ hs hx).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- Every separated sample on every Hopf circle counts towards the
ambient bound. The number of phases itself is at most 288 R. -/
theorem counts (hn : 2 ≤ n) (hR : 1 ≤ R) {s : Finset (Source n)} {t : Finset ℂ}
    (hz : ∀ z ∈ t, ‖z‖ = 1) (ht : R ≤ (t.card : ℝ))
    (ht' : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → 1/R ≤ ‖z-w‖)
    (hu : ∀ i ∈ s ×ˢ t, ‖i.2 • i.1‖ = 1)
    (hs : ∀ i ∈ s ×ˢ t, ∀ j ∈ s ×ˢ t, i ≠ j → 1/R ≤ ‖i.2 • i.1 - j.2 • j.1‖) :
    (t.card : ℝ) ≤ 288 * R ∧
    (s.card : ℝ) ≤ 12^(2*n) * 2^(2*n-1) * R^(2*n-2) ∧
    ((s ×ˢ t).card : ℝ) ≤ 12^(2*n) * 2^(2*n-1) * R^(2*n-1) := by
  letI : NeZero n := ⟨by omega⟩
  have h := total (θ := fun i : Source n × ℂ => i.2 • i.1) hR hu hs
  rw [BargmannInput.dim] at h
  refine ⟨?_,?_,h⟩
  · have h' := total (θ := id) hR hz ht'
    norm_num [Complex.finrank_real_complex] at h'
    exact h'
  · apply (mul_le_mul_right (zero_lt_one.trans_le hR)).mp
    rw [card_product,Nat.cast_mul] at h
    rw [mul_assoc,← pow_succ,show 2*n-2+1 = 2*n-1 by omega]
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans h

/-- A single family of complex phases samples each orbit. The first
factor indexes distinct complex lines and the second indexes phases. -/
def Sample (R K : ℝ) (s : Finset (Source n)) (t : Finset ℂ) : Prop :=
  (∀ x ∈ s, ‖x‖ = 1) ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ z : ℂ, ‖z‖ = 1 → 1/R ≤ ‖x - z • y‖) ∧
  (∀ z ∈ t, ‖z‖ = 1) ∧ R ≤ (t.card : ℝ) ∧ (t.card : ℝ) ≤ 288 * R ∧
  (s.card : ℝ) ≤ K * R^(2*n-2) ∧ ((s ×ˢ t).card : ℝ) ≤ K * R^(2*n-1) ∧
  (∀ z ∈ t, ∀ w ∈ t, z ≠ w → 1/R ≤ ‖z-w‖) ∧
  (∀ i ∈ s ×ˢ t, ‖i.2 • i.1‖ = 1) ∧
  (∀ i ∈ s ×ˢ t, ∀ j ∈ s ×ˢ t, i ≠ j → 1/R ≤ ‖i.2 • i.1 - j.2 • j.1‖) ∧
  ∀ u : Source n, ‖u‖ = 1 → ∃ i ∈ s ×ˢ t, ‖u - i.2 • i.1‖ ≤ 2/R

/-- The directions in Theorem 20.19, with a uniform constant. -/
theorem sample (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R →
    ∃ (s : Finset (Source n)) (t : Finset ℂ), Sample R K s t := by
  refine ⟨12^(2*n) * 2^(2*n-1),by positivity,?_⟩
  intro R hR
  obtain ⟨s,t,hx,he,hz,ht,ht',hu,hs,hc⟩ := HopfNet.directions n (zero_lt_one.trans_le hR)
  obtain ⟨hp,hl,hd⟩ := counts hn hR hz ht ht' hu hs
  exact ⟨s,t,hx,he,hz,ht,hp,hl,hd,ht',hu,hs,hc⟩

end SedenionicHopf.HopfDirections
