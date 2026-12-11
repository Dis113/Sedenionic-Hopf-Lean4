import SedenionicHopf.BargmannInput
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite sector recombination

Partition the directions using a fixed finite cover of the unit circle.
Summation of the sector bounds then costs only an absolute constant,
for both the fourth moment and the two quadratic moments.
-/

namespace SedenionicHopf.PacketSector

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type}

/-- The three moments controlled on a family of packets. -/
def Concl (s : Finset ι) (f : ι → Source 1 → ℂ) (a b : ι → Source 1 → ℝ) (L : ℝ) : Prop :=
  Integrable (fun x => ‖∑ i ∈ s, f i x‖^4) ∧
  Integrable (fun x => (∑ i ∈ s, a i x)^2) ∧
  Integrable (fun x => (∑ i ∈ s, b i x)^2) ∧
  (∫ x, ‖∑ i ∈ s, f i x‖^4) ≤ L ∧
  (∫ x, (∑ i ∈ s, a i x)^2) ≤ L ∧
  (∫ x, (∑ i ∈ s, b i x)^2) ≤ L

private theorem moment {E : Type} [NormedAddCommGroup E]
    (s : Finset ι) (t : Finset (Source 1)) (g : ι → Source 1)
    (hg : ∀ i ∈ s, g i ∈ t) {L : ℝ} (hL : 0 ≤ L)
    (f : ι → Source 1 → E) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) volume)
    (n : ℕ) (hn : n+1 ≤ 4) [DecidableEq (Source 1)]
    (h : ∀ z ∈ t, Integrable (fun x => ‖∑ i ∈ s with g i = z, f i x‖^(n+1)) ∧
      (∫ x, ‖∑ i ∈ s with g i = z, f i x‖^(n+1)) ≤ L) :
    Integrable (fun x => ‖∑ i ∈ s, f i x‖^(n+1)) ∧
    (∫ x, ‖∑ i ∈ s, f i x‖^(n+1)) ≤ ((t.card : ℝ)+1)^4 * L := by
  let F := fun z x => ∑ i ∈ s with g i = z, f i x
  let A := fun z x => ‖F z x‖^(n+1)
  let B := fun x => (t.card : ℝ)^n * ∑ z ∈ t, A z x
  have hA : ∀ z ∈ t, Integrable (A z) := fun z hz => (h z hz).1
  have hB : Integrable B := (integrable_finset_sum t hA).const_mul _
  have hp (x : Source 1) : ‖∑ i ∈ s, f i x‖^(n+1) ≤ B x := by
    have he : ∑ i ∈ s, f i x = ∑ z ∈ t, F z x :=
      (Finset.sum_fiberwise_of_maps_to hg (fun i => f i x)).symm
    rw [he]
    calc
      _ ≤ (∑ z ∈ t, ‖F z x‖)^(n+1) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun z (_ : z ∈ t) => norm_nonneg (F z x)) n
  have hI : Integrable (fun x => ‖∑ i ∈ s, f i x‖^(n+1)) := by
    refine hB.mono' ((s.aestronglyMeasurable_sum hf).norm.pow (n+1)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hp x
  refine ⟨hI, (integral_mono hI hB hp).trans ?_⟩
  dsimp only [B]
  rw [integral_const_mul, integral_finset_sum t hA]
  calc
    _ ≤ (t.card : ℝ)^n * ∑ _z ∈ t, L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => (h z hz).2) (by positivity)
    _ = (t.card : ℝ)^(n+1) * L := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, pow_succ]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hL
      exact (pow_le_pow_left₀ (Nat.cast_nonneg t.card)
        (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hn)

/-- A uniform bound on all subfamilies of chordal diameter at most one
suffices, with an absolute loss independent of the number of packets. -/
theorem combine :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1)
    (f : ι → Source 1 → ℂ) (a b : ι → Source 1 → ℝ) {L : ℝ}, 0 ≤ L →
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, AEStronglyMeasurable (f i) volume) →
    (∀ i ∈ s, AEStronglyMeasurable (a i) volume) →
    (∀ i ∈ s, AEStronglyMeasurable (b i) volume) →
    (∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, ∀ j ∈ t, ‖θ i - θ j‖ ≤ 1) → Concl t f a b L) →
    Concl s f a b (C*L) := by
  classical
  obtain ⟨t,_,ht⟩ := (isCompact_closedBall (0 : Source 1) 1).elim_nhds_subcover
    (fun w => ball w (1/2)) (fun _ _ => ball_mem_nhds _ (by norm_num))
  refine ⟨((t.card : ℝ)+1)^4, by positivity, ?_⟩
  intro ι s θ f a b L hL hθ hf ha hb h
  have hchoose : ∀ i ∈ s, ∃ z ∈ t, θ i ∈ ball z (1/2) := by
    intro i hi
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp
      (ht (mem_closedBall_zero_iff.mpr (hθ i hi).le))
    exact ⟨z,hz,hz'⟩
  choose! g hg hg' using hchoose
  have hblock (z : Source 1) : Concl (s.filter fun i => g i = z) f a b L := by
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
  obtain ⟨hfi,hf'⟩ := moment s t g hg hL f hf 3 (by decide)
    (fun z _ => ⟨(hblock z).1,(hblock z).2.2.2.1⟩)
  obtain ⟨hai,ha'⟩ := moment s t g hg hL a ha 1 (by decide) (by
    intro z _
    simp only [show 1+1 = (2 : ℕ) by rfl,Real.norm_eq_abs,sq_abs]
    exact ⟨(hblock z).2.1,(hblock z).2.2.2.2.1⟩)
  obtain ⟨hbi,hb'⟩ := moment s t g hg hL b hb 1 (by decide) (by
    intro z _
    simp only [show 1+1 = (2 : ℕ) by rfl,Real.norm_eq_abs,sq_abs]
    exact ⟨(hblock z).2.2.1,(hblock z).2.2.2.2.2⟩)
  simp only [show 1+1 = (2 : ℕ) by rfl,Real.norm_eq_abs,sq_abs] at hai ha' hbi hb'
  exact ⟨hfi,hai,hbi,hf',ha',hb'⟩

end
end SedenionicHopf.PacketSector
