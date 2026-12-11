import SedenionicHopf.OuterTreeEnumeration

/-!
# Recombining the ordered sectors in Lemma 20.18

The cover of the circle is fixed before the packet family is specified.
Choosing a single center per direction partitions the original family,
so the padded sector estimate incurs only a fixed multiplicative loss.
-/

namespace SedenionicHopf.OuterTree

open Finset Metric EuclideanWirtinger
open scoped RealInnerProductSpace

noncomputable section

/-- The sum identity applies to scalar tests and also to the packet counts. -/
theorem partition :
    ∃ T : Finset (Source 1), ∀ {ι : Type*} (s : Finset ι) (θ : ι → Source 1),
      (∀ i ∈ s, ‖θ i‖ = 1) → ∃ parts : Source 1 → Finset ι,
        (∀ z ∈ T, parts z ⊆ s) ∧
        (∀ z ∈ T, ∀ i ∈ parts z, ∀ j ∈ parts z, ‖θ i - θ j‖ ≤ 1) ∧
        ∀ {E : Type*} [AddCommMonoid E] (f : ι → E),
          ∑ z ∈ T, ∑ i ∈ parts z, f i = ∑ i ∈ s, f i := by
  classical
  obtain ⟨T, _, hT⟩ := (isCompact_closedBall (0 : Source 1) 1).elim_nhds_subcover
    (fun w => ball w (1 / 2)) (fun _ _ => ball_mem_nhds _ (by norm_num))
  refine ⟨T, ?_⟩
  intro ι s θ hθ
  have hc : ∀ i ∈ s, ∃ z ∈ T, θ i ∈ ball z (1 / 2) := by
    intro i hi
    obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hT (mem_closedBall_zero_iff.mpr (hθ i hi).le))
    exact ⟨z, hz, hz'⟩
  choose! g hg hg' using hc
  refine ⟨fun z => s.filter fun i => g i = z, fun _ _ => filter_subset _ _, ?_, ?_⟩
  · intro z _ i hi j hj
    obtain ⟨hi', ei⟩ := mem_filter.mp hi
    obtain ⟨hj', ej⟩ := mem_filter.mp hj
    have h₁ := mem_ball.mp (hg' i hi')
    have h₂ := mem_ball.mp (hg' j hj')
    rw [ei] at h₁
    rw [ej, dist_comm] at h₂
    rw [← dist_eq_norm]
    linarith only [dist_triangle (θ i) z (θ j), h₁, h₂]
  · intro E _ f
    exact sum_fiberwise_of_maps_to hg f

/-- Uniform reduction from any separated family to the padded sector problem. -/
theorem combine :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι E : Type*} [NormedAddCommGroup E] {c R B : ℝ},
      0 < c → 1 ≤ R → 0 ≤ B → ∀ (s : Finset ι) (θ : ι → Source 1),
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      ∀ f : ι → E, (∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ e : ℕ → ι, Padded t e →
        (Nat.clog 2 t.card : ℝ) + 1 ≤ levelCost (1 + 8 / c) * Real.log (2 * R) →
        (∀ ξ : Source 1, OneChange (Nat.clog 2 t.card) (fun i => 0 < ⟪ξ, θ (e i)⟫)) →
        ‖∑ i ∈ range (2 ^ Nat.clog 2 t.card), pad t.card e f i‖ ≤ B) →
      ‖∑ i ∈ s, f i‖ ≤ C * B := by
  obtain ⟨T, hT⟩ := partition
  refine ⟨(T.card : ℝ) + 1, by positivity, ?_⟩
  intro ι E _ c R B hc hR hB s θ hθ hsep f h
  obtain ⟨parts, hs, hd, he⟩ := hT s θ hθ
  have hb (z : Source 1) (hz : z ∈ T) : ‖∑ i ∈ parts z, f i‖ ≤ B := by
    rcases (parts z).eq_empty_or_nonempty with h₀|ht
    · simpa [h₀] using hB
    have hsub := hs z hz
    obtain ⟨e, hpad, _, hsize, ho⟩ := enumerate hc hR ht θ
      (fun i hi => hθ i (hsub hi)) (hd z hz)
      (fun i hi j hj => hsep i (hsub hi) j (hsub hj))
    rw [← pad_sum hpad f]
    exact h _ hsub ht e hpad hsize ho
  rw [← he f]
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

/-- The total number of directions is linear in the radius. -/
theorem card_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {R : ℝ}, 1 ≤ R →
      ∀ (s : Finset ι) (θ : ι → Source 1),
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (s.card : ℝ) ≤ C * R := by
  obtain ⟨T, hT⟩ := partition
  refine ⟨((T.card : ℝ) + 1) * (1 + 8 / c), by positivity, ?_⟩
  intro ι R hR s θ hθ hsep
  obtain ⟨parts, hs, hd, he⟩ := hT s θ hθ
  have hb (z : Source 1) (hz : z ∈ T) : ((parts z).card : ℝ) ≤ (1 + 8 / c) * R := by
    rcases (parts z).eq_empty_or_nonempty with h₀|ht
    · rw [h₀, card_empty, Nat.cast_zero]
      positivity
    have hsub := hs z hz
    obtain ⟨_, _, hsize, _⟩ := enumerate hc hR ht θ
      (fun i hi => hθ i (hsub hi)) (hd z hz)
      (fun i hi j hj => hsep i (hsub hi) j (hsub hj))
    exact hsize
  have he' := he (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at he'
  rw [← he', mul_assoc]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end

end SedenionicHopf.OuterTree
