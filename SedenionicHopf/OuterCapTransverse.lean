import SedenionicHopf.OuterCapIntegral
import SedenionicHopf.OuterProjectionIntegral

/-!
# Fourier restriction to the transverse axis

The one-dimensional Fourier transform of the line integral is the
restriction of the planar transform to the normal axis. Injectivity on
integrable functions then recovers vanishing on almost every line.
-/

namespace SedenionicHopf.OuterCapTransverse

open MeasureTheory Filter EuclideanWirtinger Packet OuterCapIntegral FourierPositive
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {θ : Source 1} {g : Source 1 → ℂ}

private theorem phase_line (hθ : ‖θ‖ = 1) (a t s : ℝ) :
    phase (line θ t s) (a • J θ) = phase t a := by
  have ho : ⟪θ,J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
  have hj : ‖J θ‖ = 1 := ((ComplexStructure.canonical 1).norm_J θ).trans hθ
  simp only [phase, line, inner_add_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ho, hj, RCLike.inner_apply, conj_trivial, one_pow, mul_one, mul_zero, zero_add]

private theorem phase_integrable (hg : Integrable g) (y : Source 1) :
    Integrable fun x => conj (phase x y) * g x := by
  have he (x) : conj (phase x y) = phase (-y) x := by
    rw [phase_symm x y]
    simp only [phase, inner_neg_left, Circle.starRingEnd_addChar]
  simp_rw [he]
  exact integrable_phase_mul _ hg

/-- Fourier slice identity for the packet chart. -/
theorem slice (hθ : ‖θ‖ = 1) (hg : Integrable g) (a : ℝ) :
    𝓕 (fun t => ∫ s, g (line θ t s)) a = 𝓕 g (a • J θ) := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have he : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have ht : Integrable (fun z : ℝ × ℝ => conj (phase (A z) (a • J θ)) * g (A z))
      ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb he).mpr (phase_integrable hg _)
  rw [← transform_volume, ← transform_volume, transform_eq, transform_eq,
    ← hm.integral_comp he (fun x => conj (phase x (a • J θ)) * g x)]
  refine Eq.trans ?_ (integral_prod_symm _ ht).symm
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [show A (s,t) = line θ t s from ha _, phase_line hθ]

/-- Vanishing of the Fourier transform on the normal axis gives
vanishing of almost every parallel line integral. -/
theorem lines_zero (hθ : ‖θ‖ = 1) (hg : Integrable g)
    (hz : ∀ a : ℝ, 𝓕 g (a • J θ) = 0) :
    ∀ᵐ t : ℝ, (∫ s, g (line θ t s)) = 0 := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have he : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have ht : Integrable (fun z : ℝ × ℝ => g (line θ z.2 z.1))
      ((volume : Measure ℝ).prod volume) := by
    have hi := (hm.integrable_comp_emb he).mpr hg
    simpa only [Function.comp_def, ha, line] using hi
  exact OuterProjectionIntegral.unique ht.integral_prod_right
    (fun a => (slice hθ hg a).trans (hz a))

end
end SedenionicHopf.OuterCapTransverse
