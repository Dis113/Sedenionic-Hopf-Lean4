import SedenionicHopf.OuterTests
import SedenionicHopf.OuterTreeEnumeration
import SedenionicHopf.PacketPacking
import SedenionicHopf.PacketPairGeometry

/-!
# Cap multiplicity after ordering and padding

The active leaves at almost every frequency inject into the original
packet centers in a ball of radius `2 * M`. Zero padding adds no active
leaves, even for arbitrary representatives of the zero class in `L²`.
-/

namespace SedenionicHopf.OuterTree

open MeasureTheory Filter Finset EuclideanWirtinger Packet OuterProjectionFourier OuterTests
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {ι : Type} {s : Finset ι} {e : ℕ → ι} {θ : ι → E} {a : ι → L²}
  {c δ R r M : ℝ}

theorem pad_cap (he : Padded s e)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i))
    (i : ℕ) : ∀ᵐ ξ, fourier (pad s.card e a i) ξ ≠ 0 → ξ ∈ cap R r M (θ (e i)) := by
  unfold pad
  split
  · exact ha _ (he.1 i)
  · rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ
    exact fun h => (h hξ).elim

private theorem center_sep (hR : 1 ≤ R) (hδ : 0 < δ) (hr : δ * R ≤ r) {u v : E}
    (h : c / R ≤ ‖u - v‖) : δ * c ≤ ‖r • u - r • v‖ := by
  have hR' := zero_lt_one.trans_le hR
  have hr' := (mul_pos hδ hR').le.trans hr
  rw [← smul_sub, norm_smul_of_nonneg hr']
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀' hR').mp h) hδ.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem overlap_bound (hc : 0 < c) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 < N ∧ ∀ {ι : Type} {R r : ℝ} {s : Finset ι} {e : ℕ → ι}
      {θ : ι → E} {a : ι → L²}, 1 ≤ R → δ * R ≤ r → r ≤ 2 * R → Padded s e →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      Overlap (Nat.clog 2 s.card) (pad s.card e a) N := by
  obtain ⟨N, hN, h⟩ := PacketPacking.bound (mul_pos hδ hc) (2 * M)
  refine ⟨N, hN, ?_⟩
  intro ι R r s e θ a hR hr hr' he hθ hsep ha
  have hsep' (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) :
      δ * c ≤ ‖r • θ i - r • θ j‖ := center_sep hR hδ hr (hsep i hi j hj hne)
  have hcap : ∀ᵐ ξ, ∀ i ∈ s, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i) :=
    (ae_ball_iff s.countable_toSet).mpr ha
  unfold Overlap
  filter_upwards [hcap, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ hz
  have hact (i : ℕ) (hi : fourier (pad s.card e a i) ξ ≠ 0) :
      i ∈ range s.card ∧ fourier (a (e i)) ξ ≠ 0 := by
    unfold pad at hi
    split at hi
    · exact ⟨mem_range.mpr (by assumption), hi⟩
    · rw [map_zero] at hi
      exact (hi hz).elim
  refine le_trans (Nat.cast_le.mpr ?_) (h s (fun i => r • θ i) hsep' ξ)
  refine card_le_card_of_injOn e ?_ ?_
  · intro i hi
    have hx := (hact i (mem_filter.mp hi).2).2
    refine mem_filter.mpr ⟨he.1 i, ?_⟩
    rw [norm_sub_rev]
    exact (PacketPairGeometry.cap_bounds hM hR ((mul_pos hδ (zero_lt_one.trans_le hR)).le.trans hr)
      hr' (hθ _ (he.1 i)) (hξ _ (he.1 i) hx)).1
  · intro i hi j hj hij
    exact he.2.1.injOn (hact i (mem_filter.mp hi).2).1 (hact j (mem_filter.mp hj).2).1 hij

end

end SedenionicHopf.OuterTree
