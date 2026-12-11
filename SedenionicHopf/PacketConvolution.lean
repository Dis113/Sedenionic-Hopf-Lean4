import SedenionicHopf.Packet

/-!
# Positive convolution and testing against bounded functions
-/

namespace SedenionicHopf.PacketConvolution

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {k a f : Source 1 → ℝ} {B : ℝ}

def conv (k a : Source 1 → ℝ) (x : Source 1) : ℝ := ∫ z, k (x-z) * a z

theorem measurable (hk : Measurable k) (ha : Measurable a) : Measurable (conv k a) := by
  have hm : Measurable (fun p : Source 1 × Source 1 => k (p.1-p.2) * a p.2) :=
    (hk.comp (measurable_fst.sub measurable_snd)).mul (ha.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem nonneg (hk : ∀ x, 0 ≤ k x) (ha : ∀ x, 0 ≤ a x) (x) :
    0 ≤ conv k a x := integral_nonneg fun _ => mul_nonneg (hk _) (ha _)

private theorem joint (hk : Integrable k) (ha : Integrable a) :
    Integrable (fun p : Source 1 × Source 1 => k (p.1-p.2) * a p.2) (volume.prod volume) := by
  have hi := hk.mul_prod ha
  exact ((measurePreserving_sub_prod volume volume).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem total (hk : Integrable k) (ha : Integrable a) :
    Integrable (conv k a) ∧ (∫ x, conv k a x) = (∫ x, k x) * ∫ z, a z := by
  refine ⟨(joint hk ha).integral_prod_left, ?_⟩
  unfold conv
  rw [integral_integral_swap (f := fun x z => k (x-z) * a z) (joint hk ha)]
  simp_rw [integral_mul_const, integral_sub_right_eq_self k, integral_const_mul]

theorem test (hk : Integrable k) (ha : Integrable a) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x => f x * conv k a x) ∧
    Integrable (fun z => a z * ∫ x, f x * k (x-z)) ∧
    (∫ x, f x * conv k a x) = ∫ z, a z * ∫ x, f x * k (x-z) := by
  have hi : Integrable (fun p : Source 1 × Source 1 => f p.1 * (k (p.1-p.2) * a p.2))
      (volume.prod volume) :=
    (joint hk ha).bdd_mul (hf.comp measurable_fst).aestronglyMeasurable ⟨B, fun _ => hb _⟩
  have he (z) : (∫ x, f x * (k (x-z) * a z)) = a z * ∫ x, f x * k (x-z) := by
    simp_rw [← mul_assoc, integral_mul_const, mul_comm _ (a z)]
  refine ⟨(total hk ha).1.bdd_mul hf.aestronglyMeasurable ⟨_,hb⟩, ?_, ?_⟩
  · exact hi.integral_prod_right.congr (Eventually.of_forall he)
  · unfold conv
    simp_rw [← integral_const_mul]
    exact (integral_integral_swap (f := fun x z => f x * (k (x-z) * a z)) hi).trans
      (integral_congr_ae (Eventually.of_forall (fun z => (he z).trans (integral_const_mul _ _).symm)))

theorem upper (ha : Integrable a) (hna : ∀ z, 0 ≤ a z)
    (hk : ∀ x, k x ≤ B) (hkn : ∀ x, 0 ≤ k x) (x) :
    conv k a x ≤ B * ∫ z, a z := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg (hkn _) (hna _)) (ha.const_mul _)
    (Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (hk _) (hna _))

/-- An everywhere bounded sum of input densities controls each row
of a convolution pairing. The dominating kernel is independent of j. -/
theorem row {ι : Type} (s : Finset ι) (k a : ι → Source 1 → ℝ)
    (hk : ∀ j ∈ s, Integrable (k j)) (ha : ∀ j ∈ s, Integrable (a j))
    (han : ∀ j ∈ s, ∀ x, 0 ≤ a j x) (ham : ∀ j ∈ s, Measurable (a j))
    (hs : ∀ z, (∑ j ∈ s, a j z) ≤ B)
    {E : Source 1 → ℝ} (hi : Integrable E) (hn : ∀ z, 0 ≤ E z)
    (hf : Measurable f) {L : ℝ} (hb : ∀ x, ‖f x‖ ≤ L)
    (he : ∀ j ∈ s, ∀ z, (∫ x, f x * k j (x-z)) ≤ E z) :
    (∫ x, f x * ∑ j ∈ s, conv (k j) (a j) x) ≤ B * ∫ z, E z := by
  have hj (j) (h : j ∈ s) := test (hk j h) (ha j h) hf hb
  have hu (j) (h : j ∈ s) : Integrable fun z => a j z * E z := by
    apply hi.bdd_mul (ham j h).aestronglyMeasurable
    refine ⟨B, fun z => ?_⟩
    rw [Real.norm_of_nonneg (han j h z)]
    exact (Finset.single_le_sum (f := fun i => a i z) (fun i h => han i h z) h).trans (hs z)
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun j h => (hj j h).1)]
  calc
    _ ≤ ∑ j ∈ s, ∫ z, a j z * E z := by
      apply Finset.sum_le_sum
      intro j h
      rw [(hj j h).2.2]
      exact integral_mono (hj j h).2.1 (hu j h)
        (fun z => mul_le_mul_of_nonneg_left (he j h z) (han j h z))
    _ ≤ _ := by
      rw [← integral_finset_sum _ hu, ← integral_const_mul]
      apply integral_mono (integrable_finset_sum _ hu) (hi.const_mul _)
      intro z
      change (∑ i ∈ s, a i z * E z) ≤ B * E z
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hs z) (hn z)

end
end SedenionicHopf.PacketConvolution
