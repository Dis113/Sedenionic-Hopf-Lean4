import SedenionicHopf.OuterCapKernel
import SedenionicHopf.PacketReconstruction
import SedenionicHopf.PacketConvolution

/-!
# Pointwise domination by an averaged packet energy

The reproducing identity holds everywhere for the continuous inverse
transform of an integrable spectrum. An exceptional null set in the
spectral support condition does not affect this identity.
-/

namespace SedenionicHopf.OuterCap

open MeasureTheory Filter EuclideanWirtinger Packet PacketTube PacketConvolution
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private PacketReconstruction.exchange from SedenionicHopf.PacketReconstruction

variable {M R : ℝ} {θ : Source 1} {f m : Source 1 → ℂ}

private theorem continuous_inverse (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  have he : 𝓕⁻ f = fun x => 𝓕 f (-x) :=
    funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)
  rw [he]
  exact (FourierPositive.continuous_transform hf).comp continuous_neg

private theorem reproduce (hf : Integrable f) (hm : Continuous m) (hi : Integrable m)
    (hk : Integrable (𝓕⁻ m)) (hs : ∀ᵐ ξ, f ξ ≠ 0 → m ξ = 1) (x : Source 1) :
    (∫ z, 𝓕⁻ m z * 𝓕⁻ f (x-z)) = 𝓕⁻ f x := by
  have ht : Integrable (𝓕 m) := by
    change Integrable (fun z => 𝓕 m z)
    have hj : Integrable (fun z => 𝓕⁻ m z) := hk
    simpa only [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg] using hj.comp_neg
  rw [PacketReconstruction.exchange hk hf x, hm.fourier_inversion_inv hi ht,
    Real.fourierIntegralInv_eq, Real.fourierIntegralInv_eq]
  apply integral_congr_ae
  filter_upwards [hs] with ξ hξ
  by_cases h : f ξ = 0
  · simp only [h, zero_mul]
  · simp only [hξ h, mul_one]

private theorem integrable_weight (hf : Integrable f) (hR : 1 ≤ R)
    (hp : Integrable (tube R θ)) (x : Source 1) :
    Integrable fun z => tube R θ z * ‖𝓕⁻ f (x-z)‖^2 := by
  have hc : Continuous (fun z => ‖𝓕⁻ f (x-z)‖^2) :=
    ((continuous_inverse hf).comp (continuous_const.sub continuous_id)).norm.pow _
  refine (hp.mul_const ((∫ ξ, ‖f ξ‖)^2)).mono'
    (hp.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with z
  have hn := tube_nonneg hR θ z
  rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _)),
    Real.fourierIntegralInv_eq_fourierIntegral_neg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (FourierPositive.norm_transform_le volume f _) _) hn

/-- The cap energy is controlled by convolution with the positive tube.
Only the cap size enters the constant. -/
theorem bound_ae (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ f : Source 1 → ℂ, Integrable f → (∀ᵐ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ x, ‖𝓕⁻ f x‖^2 ≤ C * conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2) x := by
  obtain ⟨K,hK,hm⟩ := OuterCapKernel.exists_multiplier hM
  have hm0 := mass_nonneg
  refine ⟨((mass+1)*K)^2, by positivity, ?_⟩
  intro R hR r θ hθ f hf hs x
  obtain ⟨m,hc,ht,hu,hk⟩ := hm hR r θ hθ
  have hi : Integrable m := hc.integrable_of_hasCompactSupport ht
  obtain ⟨hp,hb⟩ := PacketTube.bound hR hθ
  have hj : Integrable (𝓕⁻ m) := (hp.const_mul K).mono'
    (continuous_inverse hi).aestronglyMeasurable (Eventually.of_forall hk)
  have he := reproduce hf hc hi hj (hs.mono fun ξ hξ h => hu ξ (hξ h)) x
  have hw := PacketReconstruction.weighted
    (f := fun z => 𝓕⁻ m z * 𝓕⁻ f (x-z)) (q := fun z => ‖𝓕⁻ f (x-z)‖^2) (A := K)
    mass_nonneg hp (tube_nonneg hR θ) hb (integrable_weight hf hR hp x)
    (fun z => by
      rw [norm_mul, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _))
    (fun _ => sq_nonneg _)
  rw [he] at hw
  rw [conv, ← integral_sub_left_eq_self
    (fun z => tube R θ (x-z) * ‖𝓕⁻ f z‖^2) volume x]
  simp only [sub_sub_cancel]
  exact hw

/-- Pointwise spectral support version for the packet multipliers. -/
theorem bound (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ f : Source 1 → ℂ, Integrable f → (∀ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ x, ‖𝓕⁻ f x‖^2 ≤ C * conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2) x := by
  obtain ⟨C,hC,hb⟩ := bound_ae hM
  exact ⟨C,hC,fun hR r θ hθ f hf hs => hb hR r θ hθ f hf (Eventually.of_forall hs)⟩

end
end SedenionicHopf.OuterCap
