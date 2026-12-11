import SedenionicHopf.HopfPacking
import SedenionicHopf.HopfCapChart

/-!
# Bounded multiplicity of the caps and of the endpoint balls

The frequency centers and the shifted endpoints both lie on spheres.
An isometry of the directions preserves the separation, so one count
controls both families.
-/

namespace SedenionicHopf.HopfOverlap

open EuclideanWirtinger HopfPacking HopfCapChart Finset Metric

noncomputable section

variable {n : ℕ} {ι : Type} {s : Finset ι} {θ : ι → Source n} {R r l M : ℝ}

/-- Overlap of all closed caps, independent of the chosen multipliers. -/
theorem caps (hn : 2 ≤ n) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r : ℝ} {s : Finset ι} {θ : ι → Source n},
    1 ≤ R → R/2 ≤ r → (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
    ∀ ξ, ∃ u : Finset ι, (∀ i, i ∈ u ↔ i ∈ s ∧ ξ ∈ cap R r M (θ i)) ∧ (u.card : ℝ) ≤ K := by
  classical
  obtain ⟨C,hC,hh⟩ := local_count hn
  refine ⟨C*(1+2*M)^(2*n-1),by positivity,?_⟩
  intro ι R r s θ hR hr hθ hsep ξ
  let u := s.filter fun i => ξ ∈ cap R r M (θ i)
  refine ⟨u,fun i => mem_filter,?_⟩
  have hu : u ⊆ s := filter_subset _ _
  refine hh (θ := θ) hR hr (by positivity : 0 ≤ 2*M) ξ
    (fun i hi => hθ i (hu hi)) (fun i hi j hj => hsep i (hu hi) j (hu hj)) ?_
  exact fun i hi => displacement hR (hθ i (hu hi)) (mem_filter.mp hi).2

/-- The shifted centers used for the densities in (hopfpack39). -/
def endpoint (r l : ℝ) (θ : Source n) := -(r/l) • (ComplexStructure.canonical n).J θ

/-- The unit balls at the shifted centers have uniformly bounded overlap. -/
theorem endpoints (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r l : ℝ} {s : Finset ι} {θ : ι → Source n},
    1 ≤ R → R/2 ≤ r/l → (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
    ∀ x, ((s.filter fun i => ‖x - endpoint r l (θ i)‖ ≤ 1).card : ℝ) ≤ K := by
  obtain ⟨C,hC,hh⟩ := local_count hn
  refine ⟨C*(1+1)^(2*n-1),by positivity,?_⟩
  intro ι R r l s θ hR hr hθ hsep x
  let J := (ComplexStructure.canonical n).J
  let u := s.filter fun i => ‖x - endpoint r l (θ i)‖ ≤ 1
  have hu : u ⊆ s := filter_subset _ _
  apply hh (θ := fun i => -(J (θ i))) hR hr zero_le_one x
  · intro i hi
    rw [norm_neg,J.norm_map,hθ i (hu hi)]
  · intro i hi j hj hij
    rw [neg_sub_neg,← map_sub,J.norm_map]
    exact hsep j (hu hj) i (hu hi) hij.symm
  · intro i hi
    rw [smul_neg]
    simpa only [endpoint,neg_smul,J] using (mem_filter.mp hi).2

end
end SedenionicHopf.HopfOverlap
