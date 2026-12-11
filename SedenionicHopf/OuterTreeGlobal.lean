import SedenionicHopf.OuterTreeCombine
import SedenionicHopf.OuterTreeOverlap
import SedenionicHopf.OuterTreeTransfer

/-!
# From a padded sector estimate to the full directional test

The three budgets are those of Lemma 20.18. The constants for the number
of sectors and the overlap are uniform in the radius and packet family.
-/

namespace SedenionicHopf.OuterTree

open MeasureTheory Filter Finset EuclideanWirtinger Packet OuterProjectionFourier
  OuterTests OuterBudget OuterTail
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- It suffices to test an ordered family of dyadic length with bounded
overlap. The original tail budget counts every direction once. -/
theorem global_bound {c δ M : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ {ι : Type} {R r U D W B : ℝ},
      1 ≤ R → δ * R ≤ r → r ≤ 2 * R → 0 ≤ B →
      ∀ (s : Finset ι) (θ : ι → E) (a : ι → L²) (f : L²),
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ U →
      Bound volume (fun x => (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) W →
      (∑ i ∈ s, ∫ ξ in {ξ | r - (M + 2) / R ≤ ⟪ξ, θ i⟫}, ‖fourier f ξ‖ ^ 2) ≤ D →
      (∀ (m : ℕ) (φ : ℕ → E) (b : ℕ → L²),
        (m : ℝ) + 1 ≤ levelCost (1 + 8 / c) * Real.log (2 * R) →
        (∀ i ∈ range (2 ^ m), ‖φ i‖ = 1) →
        (∀ i ∈ range (2 ^ m), ∀ᵐ ξ, fourier (b i) ξ ≠ 0 → ξ ∈ cap R r M (φ i)) →
        Ordered m φ → Overlap m b N →
        (∑ i ∈ range (2 ^ m), ∫ x, ‖b i x‖ ^ 2) ≤ U →
        Bound volume (fun x => (∑ i ∈ range (2 ^ m), tubeEnergy R (b i) (φ i) x) ^ 2) W →
        (∑ i ∈ range (2 ^ m), tail R r M f (b i) (φ i)) ≤ D →
        ‖∫ x, f x * conj (total m b x)‖ ≤ B) →
      ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ ≤ C * B := by
  obtain ⟨C, hC, hcombine⟩ := combine
  obtain ⟨N, hN, hoverlap⟩ := overlap_bound hc hδ hM
  refine ⟨C, N, hC, hN, ?_⟩
  intro ι R r U D W B hR hr hr' hB s θ a f hθ hsep ha hU hW hD hsector
  rw [sum_pairing]
  refine hcombine hc hR hB s θ hθ hsep (fun j => (inner (a j) f : ℂ)) ?_
  intro t ht _ e he hm ho
  rw [← pad_pairing a f he]
  have hθ' := fun i (hi : i ∈ t) => hθ i (ht hi)
  have ha' := fun i (hi : i ∈ t) => ha i (ht hi)
  have hsep' := fun i (hi : i ∈ t) j (hj : j ∈ t) => hsep i (ht hi) j (ht hj)
  exact hsector _ (fun i => θ (e i)) (pad t.card e a) hm
    (fun i _ => hθ' _ (he.1 i)) (fun i _ => pad_cap he ha' i)
    (Eventually.of_forall ho) (hoverlap hR hr hr' he hθ' hsep' ha')
    ((pad_energy a ht he).trans hU) (pad_tube hR ht he hW)
    ((pad_tail R r M a f θ ht he).trans hD)

end

end SedenionicHopf.OuterTree
