import SedenionicHopf.GaussianWindowNorms
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite sector recombination

Partition the directions using a fixed finite cover of the unit sphere.
Summation of the sector bounds then costs a constant depending only on n.
-/

namespace SedenionicHopf.TubeSumSector

open MeasureTheory Metric EuclideanWirtinger
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}

/-- Integrable square of a sector sum with bounded mass. -/
def Concl (s : Finset ι) (a : ι → Source n → ℝ) (L : ℝ) : Prop :=
  Integrable (fun x => (∑ i ∈ s, a i x)^2) ∧
  (∫ x, (∑ i ∈ s, a i x)^2) ≤ L

private theorem moment
    (s : Finset ι) (t : Finset (Source n)) (g : ι → Source n)
    (hg : ∀ i ∈ s, g i ∈ t) {L : ℝ} (hL : 0 ≤ L)
    (a : ι → Source n → ℝ) (ha : ∀ i ∈ s, AEStronglyMeasurable (a i) volume)
    [DecidableEq (Source n)]
    (h : ∀ z ∈ t, Concl (s.filter fun i => g i = z) a L) :
    Concl s a (((t.card : ℝ)+1)^2 * L) := by
  let F := fun z x => ∑ i ∈ s with g i = z, a i x
  let A := fun z x => F z x ^ 2
  let B := fun x => (t.card : ℝ) * ∑ z ∈ t, A z x
  have hA : ∀ z ∈ t, Integrable (A z) := fun z hz => (h z hz).1
  have hB : Integrable B := (integrable_finset_sum t hA).const_mul _
  have hp (x : Source n) : (∑ i ∈ s, a i x)^2 ≤ B x := by
    have he : ∑ i ∈ s, a i x = ∑ z ∈ t, F z x :=
      (Finset.sum_fiberwise_of_maps_to hg (fun i => a i x)).symm
    rw [he]
    exact sq_sum_le_card_mul_sum_sq (s := t) (f := fun z => F z x)
  have hI : Integrable (fun x => (∑ i ∈ s, a i x)^2) := by
    refine hB.mono' ((s.aestronglyMeasurable_sum ha).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp x
  refine ⟨hI, (integral_mono hI hB hp).trans ?_⟩
  dsimp only [B]
  rw [integral_const_mul, integral_finset_sum t hA]
  calc
    _ ≤ (t.card : ℝ) * ∑ _z ∈ t, L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => (h z hz).2) (by positivity)
    _ = (t.card : ℝ)^2 * L := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg t.card)
      (le_add_of_nonneg_right zero_le_one) _) hL

/-- A uniform bound on all subfamilies of chordal diameter at most one
suffices, with a loss independent of the number of packets. -/
theorem combine (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source n)
    (a : ι → Source n → ℝ) {L : ℝ}, 0 ≤ L →
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, AEStronglyMeasurable (a i) volume) →
    (∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, ∀ j ∈ t, ‖θ i - θ j‖ ≤ 1) → Concl t a L) →
    Concl s a (C*L) := by
  classical
  obtain ⟨t,_,ht⟩ := (isCompact_closedBall (0 : Source n) 1).elim_nhds_subcover
    (fun w => ball w (1/2)) (fun _ _ => ball_mem_nhds _ (by norm_num))
  refine ⟨((t.card : ℝ)+1)^2, by positivity, ?_⟩
  intro ι s θ a L hL hθ ha h
  have hchoose : ∀ i ∈ s, ∃ z ∈ t, θ i ∈ ball z (1/2) := by
    intro i hi
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp
      (ht (mem_closedBall_zero_iff.mpr (hθ i hi).le))
    exact ⟨z,hz,hz'⟩
  choose! g hg hg' using hchoose
  have hblock (z : Source n) : Concl (s.filter fun i => g i = z) a L := by
    refine h _ (Finset.filter_subset _ _) ?_
    intro i hi j hj
    obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
    have hi₁ := mem_ball.mp (hg' i hi')
    have hj₁ := mem_ball.mp (hg' j hj')
    rw [hi''] at hi₁
    rw [hj'',dist_comm] at hj₁
    rw [← dist_eq_norm]
    linarith only [dist_triangle (θ i) z (θ j),hi₁,hj₁]
  exact moment s t g hg hL a ha (fun z _ => hblock z)

end
end SedenionicHopf.TubeSumSector
