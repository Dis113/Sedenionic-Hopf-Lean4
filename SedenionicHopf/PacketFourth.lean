import SedenionicHopf.PacketPairGeometry
import SedenionicHopf.PacketPacking
import SedenionicHopf.PacketPairFourier
import Mathlib.Algebra.Order.Chebyshev

/-!
# Almost orthogonality for packet pairs in a sector

At each sum frequency, the centers of the active input packets lie in
two disks of fixed radius. Packing bounds the number of ordered pairs
there. Fourier inversion then gives the fourth moment estimate with a
constant independent of the radius and the number of packets.
-/

namespace SedenionicHopf.PacketFourth

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PacketPairGeometry PacketPairFourier
open scoped Pointwise Convolution Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem restricted {α : Type} {s t : Finset α} (ht : t ⊆ s)
    (g : α → ℂ) (hs : ∀ i ∈ s, g i ≠ 0 → i ∈ t) :
    ‖∑ i ∈ s, g i‖^2 ≤ (t.card : ℝ) * ∑ i ∈ s, ‖g i‖^2 := by
  have he : ∑ i ∈ t, g i = ∑ i ∈ s, g i :=
    Finset.sum_subset ht fun i hi hi' => by
      by_contra h
      exact hi' (hs i hi h)
  rw [← he]
  calc
    _ ≤ (∑ i ∈ t, ‖g i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t.card : ℝ) * ∑ i ∈ t, ‖g i‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ht
      fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem local_bound {ι : Type} (s : Finset ι) (θ : ι → Source 1)
    {M R r N : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) (hr : 1+4*M ≤ r) (hr' : r ≤ 2*R)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, ‖θ i - θ j‖ ≤ 1)
    (hN : ∀ y : Source 1, ((s.filter fun i => ‖r • θ i - y‖ ≤ radius M).card : ℝ) ≤ N)
    (f : ι → Source 1 → ℂ) (hf : ∀ i ∈ s, ∀ ξ, f i ξ ≠ 0 → ξ ∈ cap R r M (θ i))
    (ξ : Source 1) :
    ‖∑ p ∈ s ×ˢ s, pair f p ξ‖^2 ≤ (2*N)^2 * ∑ p ∈ s ×ˢ s, ‖pair f p ξ‖^2 := by
  classical
  obtain ⟨z,w,hw⟩ := centers hM hR hr hr' ξ
  let block := fun y => s.filter fun i => ‖r • θ i - y‖ ≤ radius M
  let u := block z ∪ block w
  have hu : u ⊆ s := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (u.card : ℝ) ≤ 2*N := by
    calc
      _ ≤ (((block z).card + (block w).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_union_le _ _)
      _ ≤ _ := by rw [Nat.cast_add, two_mul]; exact add_le_add (hN z) (hN w)
  have hmem : ∀ i ∈ s, ∀ j ∈ s, ∀ {x y}, f i x ≠ 0 → f j y ≠ 0 → x + y = ξ → i ∈ u := by
    intro i hi j hj x y hx hy hxy
    rcases hw (hθ i hi) (hθ j hj) (hs i hi j hj) (hf i hi x hx) (hf j hj y hy) hxy with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,h⟩))
  have hup : u ×ˢ u ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨hu hi,hu hj⟩
  refine (restricted hup (fun p => pair f p ξ) ?_).trans ?_
  · intro p hp he
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
    have hxy : ξ ∈ Function.support (f p.1) + Function.support (f p.2) :=
      support_convolution_subset (μ := volume) (ContinuousLinearMap.mul ℂ ℂ) he
    obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_add.mp hxy
    exact Finset.mem_product.mpr ⟨hmem p.1 hi p.2 hj hx hy hxy,
      hmem p.2 hj p.1 hi hy hx ((add_comm _ _).trans hxy)⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _

/-- The implicit constant depends only on the cap width and the
separation of centers. No angular ordering of the packets is required. -/
theorem sector {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1) {R r : ℝ},
    1 ≤ R → 1+4*M ≤ r → r ≤ 2*R →
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ ‖r • θ i - r • θ j‖) →
    (∀ i ∈ s, ∀ j ∈ s, ‖θ i - θ j‖ ≤ 1) →
    ∀ f : ι → Source 1 → ℂ, (∀ i ∈ s, Continuous (f i)) →
    (∀ i ∈ s, HasCompactSupport (f i)) →
    (∀ i ∈ s, ∀ ξ, f i ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
    (∀ i ∈ s, Integrable fun x => ‖𝓕⁻ (f i) x‖^2) →
    Integrable (fun x => ‖∑ i ∈ s, 𝓕⁻ (f i) x‖^4) ∧
    Integrable (fun x => (∑ i ∈ s, ‖𝓕⁻ (f i) x‖^2)^2) ∧
    (∫ x, ‖∑ i ∈ s, 𝓕⁻ (f i) x‖^4) ≤ C * ∫ x, (∑ i ∈ s, ‖𝓕⁻ (f i) x‖^2)^2 := by
  obtain ⟨N,hN,hpack⟩ := PacketPacking.bound hc (radius M)
  refine ⟨(2*N)^2, by positivity, ?_⟩
  intro ι s θ R r hR hr hr' hθ hsep hs f hf hk hcap hL
  exact fourth s f hf hk hL
    (local_bound s θ hM hR hr hr' hθ hs (hpack s (fun i => r • θ i) hsep) f hcap)

end
end SedenionicHopf.PacketFourth
