import SedenionicHopf.SliceVolume
import SedenionicHopf.BargmannInput

/-!
# Averaging affine slices by their offset

The offset ranges over an ambient ball. Fubini converts the resulting
multiplicity into a planar area at each frequency. This permits all
frames to share the same offset measure.
-/

namespace SedenionicHopf.SliceFubini

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  SliceFrames
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ} {f : Source n → ℝ}

private theorem vertical (a : Frame n) (R : ℝ) (f : Source n → ℝ) (z : ℝ × ℝ) :
    (∫ θ in ball (0 : Source n) (R/4), f (θ + a.T z)) =
    ∫ ξ, (SliceVolume.sectionSet a R ξ).indicator (fun _ => f ξ) z := by
  rw [← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self (fun ξ => (SliceVolume.sectionSet a R ξ).indicator
      (fun _ => f ξ) z) (a.T z)]
  apply integral_congr_ae
  filter_upwards with θ
  have he : z ∈ SliceVolume.sectionSet a R (θ + a.T z) ↔ θ ∈ ball 0 (R/4) := by
    change θ + a.T z - a.T z ∈ ball 0 (R/4) ↔ _
    rw [show θ + a.T z - a.T z = θ by abel]
  by_cases hz : θ ∈ ball 0 (R/4)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (he.mpr hz)]
  · rw [Set.indicator_of_not_mem hz, Set.indicator_of_not_mem (mt he.mp hz)]

/-- The sliced energies are integrable in the offset. Their integral
is the original energy with the area of the section as a weight. -/
theorem average (a : Frame n) (hr : 0 < R) (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0 ≤ f ξ) :
    let B := ball (0 : Source n) (R/4)
    let u := fun θ => ∫ z, f (θ + a.T z)
    let v := fun ξ => volume.real (SliceVolume.sectionSet a R ξ) * f ξ
    (∀ᵐ θ ∂volume.restrict B, Integrable (fun z => f (θ + a.T z))) ∧
      IntegrableOn u B ∧ Integrable v ∧ (∫ θ in B, u θ) = ∫ ξ, v ξ := by
  intro B u v
  let D := {p : Source n × (ℝ × ℝ) | p.1 - a.T p.2 ∈ B}
  let K := D.indicator (fun p => f p.1)
  have ha := a.T.continuous_of_finiteDimensional
  have hd : MeasurableSet D := (isOpen_ball.preimage
    (continuous_fst.sub (ha.comp continuous_snd))).measurableSet
  have hk : Measurable K := (hf.comp measurable_fst).indicator hd
  have hkn (p) : 0 ≤ K p := Set.indicator_nonneg (fun x _ => hn x.1) _
  have hsec (ξ : Source n) (z : ℝ × ℝ) :
      K (ξ,z) = (SliceVolume.sectionSet a R ξ).indicator (fun _ => f ξ) z := by
    simp only [K,D,SliceVolume.sectionSet,Set.indicator,Set.mem_setOf_eq,B]
  have he (ξ : Source n) : (∫ z, K (ξ,z)) = v ξ := by
    simp_rw [hsec]
    rw [integral_indicator (SliceVolume.measurable a R ξ), setIntegral_const, smul_eq_mul]
  have hiv : Integrable v := by
    have hm : AEStronglyMeasurable v volume := by
      rw [← funext he]
      exact hk.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine (hi.const_mul (SliceVolume.C * R^2)).mono' hm ?_
    filter_upwards with ξ
    unfold v
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hn ξ))]
    exact mul_le_mul_of_nonneg_right (SliceVolume.upper a hr ξ) (hn ξ)
  have hki : Integrable K (volume.prod volume) := by
    refine (integrable_prod_iff hk.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with ξ
      simp_rw [hsec]
      have hu : IntegrableOn (fun _ => f ξ) (SliceVolume.sectionSet a R ξ) :=
        integrableOn_const.mpr (Or.inr (SliceVolume.finite a hr ξ))
      exact (integrable_indicator_iff (SliceVolume.measurable a R ξ)).mpr hu
    · simp_rw [Real.norm_of_nonneg (hkn _),he]
      exact hiv
  have hv (z : ℝ × ℝ) : (∫ θ in B, f (θ + a.T z)) = ∫ ξ, K (ξ,z) := by
    simp_rw [hsec]
    exact vertical a R f z
  let F := fun p : Source n × (ℝ × ℝ) => f (p.1 + a.T p.2)
  have hFi : Integrable F ((volume.restrict B).prod volume) := by
    have hm : Measurable F := hf.comp (continuous_fst.add (ha.comp continuous_snd)).measurable
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with z
      exact (hi.comp_add_right (a.T z)).integrableOn
    · simp only [F,Real.norm_of_nonneg (hn _),hv]
      exact hki.integral_prod_right
  refine ⟨hFi.prod_right_ae,hFi.integral_prod_left,hiv,?_⟩
  unfold u
  rw [← funext he]
  exact (integral_integral_swap (f := fun θ z => f (θ + a.T z)) hFi).trans ((integral_congr_ae
    (Eventually.of_forall hv)).trans (integral_integral_swap (f := fun ξ z => K (ξ,z)) hki).symm)

end
end SedenionicHopf.SliceFubini
