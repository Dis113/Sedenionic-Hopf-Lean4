import SedenionicHopf.TubeSumSquare
import SedenionicHopf.TubeSumSector

/-!
# Square of the sum of shifted tube convolutions

The Gaussian budget gives a joint bound in every sector. A finite cover
of the unit sphere then removes the angular restriction.
-/

namespace SedenionicHopf.TubeSum

open MeasureTheory EuclideanWirtinger Tube TubeSumConvolution
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The constant is uniform over finite families of unit directions,
including repeated directions, and over the allowed shifts and scales. -/
theorem bound {n : ℕ} (hd : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r l S : ℝ} (s : Finset ι) (θ : ι → Source n)
      (a : ι → Source n → ℝ), 1 ≤ R → 0 ≤ r → r ≤ 2*R → 1 ≤ l → 1 ≤ S →
      (∀ i ∈ s, ‖θ i‖ = 1) → (∀ i ∈ s, Measurable (a i)) →
      (∀ i ∈ s, ∀ x, 0 ≤ a i x) →
      (∀ x, (∑ i ∈ s, a i x) ≤ L * Real.exp (-π * ‖x‖^2 / S^2)) →
      let F (x) := ∑ i ∈ s, conv (profile R r l (θ i)) (a i) x
      Integrable (fun x => F x ^ 2) ∧
      (∫ x, F x ^ 2) ≤ K * S^(2*n) * R^(2*n-2) := by
  obtain ⟨D,hD,hcombine⟩ := TubeSumSector.combine n
  let X := L^2 * TubeSumDyadic.C n
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (TubeSumDyadic.C_nonneg n)
  refine ⟨D*X+1, by positivity, ?_⟩
  intro ι R r l S s θ a hR hr hr' hl hS hθ ha hn hb
  let f (i) := conv (profile R r l (θ i)) (a i)
  obtain ⟨hi,ht⟩ := TubeSumSquare.budget s a hS hL ha hn hb
  have hm (i) (h : i ∈ s) : Measurable (f i) :=
    TubeSumConvolution.measurable (profile_cont hR r l _).measurable (ha i h)
  have hsector (t : Finset ι) (hs : t ⊆ s)
      (hc : ∀ i ∈ t, ∀ j ∈ t, ‖θ i - θ j‖ ≤ 1) :
      TubeSumSector.Concl t f (X * S^(2*n) * R^(2*n-2)) :=
    TubeSumSquare.sector hd t θ a hR hr hr' hl (fun i h => hθ i (hs h)) hc
      (fun i h => hi i (hs h)) (fun i h => ha i (hs h)) (fun i h => hn i (hs h))
      hL (ht t hs).1 (ht t hs).2
  have hRp := zero_lt_one.trans_le hR
  have hSp := zero_lt_one.trans_le hS
  obtain ⟨hfi,hfe⟩ := hcombine s θ f (by positivity : 0 ≤ X * S^(2*n) * R^(2*n-2))
    hθ (fun i h => (hm i h).aestronglyMeasurable) hsector
  refine ⟨hfi,hfe.trans ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (by positivity)

end
end SedenionicHopf.TubeSum
