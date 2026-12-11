import SedenionicHopf.PacketDyadic
import SedenionicHopf.PacketShift

/-!
# Sector square function estimate for the displaced tube envelopes
-/

namespace SedenionicHopf.PacketSquare

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PacketTube PacketConvolution PacketShift
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type} {R r l S L : ℝ} {θ φ : Source 1}

/-- The origin of the relative displacement is the first endpoint.
Reflecting the second (even) tube fixes the sign of the translation. -/
private theorem overlap (R r l : ℝ) (θ φ z w : Source 1) :
    (∫ x, profile R r l θ (x-z) * profile R r l φ (x-w)) =
      ∫ x, tube R θ x * tube R φ (w-z+shift r l θ-shift r l φ-x) := by
  have he (x) : tube R φ (-x) = tube R φ x := by
    simp only [tube,weight,inner_neg_left,abs_neg]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun x => profile R r l θ (x-z) * profile R r l φ (x-w)) (z-shift r l θ)]
  apply integral_congr_ae
  filter_upwards with x
  unfold profile
  rw [show x+(z-shift r l θ)-z+shift r l θ = x by abel,
    show x+(z-shift r l θ)-w+shift r l φ = -(w-z+shift r l θ-shift r l φ-x) by abel,he]

/-- The pointwise budget for the endpoint functions also controls
their total mass and every subfamily. -/
theorem budget (s : Finset ι) (a : ι → Source 1 → ℝ)
    (hS : 1 ≤ S) (hL : 0 ≤ L) (ha : ∀ i ∈ s, Measurable (a i))
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hb : ∀ x, (∑ i ∈ s, a i x) ≤ L * Real.exp (-π * ‖x‖^2 / S^2)) :
    (∀ i ∈ s, Integrable (a i)) ∧
    ∀ t : Finset ι, t ⊆ s → (∀ x, (∑ i ∈ t, a i x) ≤ L) ∧
      (∑ i ∈ t, ∫ z, a i z) ≤ L*S^2 := by
  have hs := zero_lt_one.trans_le hS
  obtain ⟨hi,he⟩ := GaussianWindowNorms.gaussian (n := 1) (show 0 < S^2 by positivity)
  have hj (i) (h : i ∈ s) : Integrable (a i) := by
    refine (hi.const_mul L).mono' (ha i h).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hn i h x)]
    exact (Finset.single_le_sum (f := fun i => a i x) (fun j hj => hn j hj x) h).trans (hb x)
  refine ⟨hj, ?_⟩
  intro t ht
  have hu (x) := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a i x) ht
    (fun i h _ => hn i h x)).trans (hb x)
  constructor
  · intro x
    exact (hu x).trans (mul_le_of_le_one_right hL (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
        (sq_nonneg _))))
  · rw [← integral_finset_sum _ (fun i hi => hj i (ht hi))]
    refine (integral_mono (integrable_finset_sum _ (fun i hi => hj i (ht hi)))
      (hi.const_mul L) hu).trans_eq ?_
    rw [integral_const_mul,he,pow_one]

set_option maxHeartbeats 500000 in
/-- Sum the row estimates against the first endpoint. The common
dyadic majorant absorbs the full sum over the second endpoint. -/
theorem sector (s : Finset ι) (θ : ι → Source 1) (a : ι → Source 1 → ℝ)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hc : ∀ i ∈ s, ∀ j ∈ s, ‖θ i-θ j‖ ≤ 1)
    (hi : ∀ i ∈ s, Integrable (a i)) (ha : ∀ i ∈ s, Measurable (a i))
    (hn : ∀ i ∈ s, ∀ x, 0 ≤ a i x) (hL : 0 ≤ L)
    (hs : ∀ z, (∑ j ∈ s, a j z) ≤ L) (ht : (∑ j ∈ s, ∫ z, a j z) ≤ L*S^2) :
    let F (x) := ∑ i ∈ s, conv (profile R r l (θ i)) (a i) x
    Integrable (fun x => F x ^ 2) ∧
    (∫ x, F x ^ 2) ≤ L^2 * PacketDyadic.C * S^2 * Real.log (2*R) := by
  intro F
  let k (i) := profile R r l (θ i)
  have hk (i) (h : i ∈ s) : Integrable (k i) := (profile_mass hR (hθ i h) r l).1
  have hm (i) : Continuous (k i) := profile_cont hR r l _
  have hp (i) (x) : 0 ≤ k i x := tube_nonneg hR _ _
  have hu (i) (x) : k i x ≤ 1 := tube_le hR _ _
  have hmF : Measurable F := by
    unfold F
    exact Finset.measurable_sum _ fun i h =>
      PacketConvolution.measurable (hm i).measurable (ha i h)
  have hbF (x) : ‖F x‖ ≤ L*S^2 := by
    have hnn : 0 ≤ F x := Finset.sum_nonneg (fun i h =>
      PacketConvolution.nonneg (hp i) (hn i h) x)
    rw [Real.norm_of_nonneg hnn]
    unfold F
    apply le_trans _ ht
    apply Finset.sum_le_sum
    intro i h
    exact (upper (hi i h) (hn i h) (hu i) (hp i) x).trans_eq (one_mul _)
  have hj (i) (h : i ∈ s) := test (hk i h) (hi i h) hmF hbF
  let B := L * (PacketDyadic.C * Real.log (2*R))
  have hrow (i) (h : i ∈ s) (z : Source 1) : (∫ x, F x * k i (x-z)) ≤ B := by
    obtain ⟨E,_,hE,hEn,hEm,hEc⟩ := PacketDyadic.bound hR (hθ i h)
    have he (j) (hj : j ∈ s) (w) :
        (∫ x, k i (x-z) * k j (x-w)) ≤ E (w-z) := by
      unfold k
      rw [overlap]
      exact hEc hr hr' hl (hθ j hj) (hc i h j hj) _
    have hb (x) : ‖k i (x-z)‖ ≤ 1 := by rw [Real.norm_of_nonneg (hp _ _)]; exact hu _ _
    simp_rw [mul_comm (F _)]
    refine (row (f := fun x => k i (x-z)) (E := fun w => E (w-z)) s k a hk hi hn ha hs (hE.comp_sub_right z) (fun _ => hEn _)
      ((hm i).comp (continuous_id.sub continuous_const)).measurable hb he).trans ?_
    unfold B
    rw [integral_sub_right_eq_self E]
    exact mul_le_mul_of_nonneg_left hEm hL
  have he : (fun x => F x^2) = fun x => ∑ i ∈ s, F x * conv (k i) (a i) x := by
    funext x
    rw [sq,← Finset.mul_sum]
  have hlog : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := mul_nonneg hL (mul_nonneg PacketDyadic.C_nonneg hlog)
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i h => (hj i h).1), ?_⟩
  rw [integral_finset_sum _ (fun i h => (hj i h).1)]
  calc
    _ ≤ ∑ i ∈ s, (∫ z, a i z) * B := by
      apply Finset.sum_le_sum
      intro i h
      rw [(hj i h).2.2, ← integral_mul_const]
      exact integral_mono (hj i h).2.1 ((hi i h).mul_const B)
        (fun z => mul_le_mul_of_nonneg_left (hrow i h z) (hn i h z))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right ht hB).trans_eq ?_
      unfold B
      ring

end
end SedenionicHopf.PacketSquare
