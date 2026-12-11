import SedenionicHopf.DampTailCount
import SedenionicHopf.OuterTail
import SedenionicHopf.RestrictBands

/-!
# Integrated half-plane bounds for weighted Fourier energy
-/

namespace SedenionicHopf.DampTailBound

open EuclideanWirtinger Finset Packet MeasureTheory Filter OuterProjectionFourier
open scoped Real RealInnerProductSpace FourierTransform

noncomputable section

local notation "E" => Source 1

local notation "L²" => Lp ℂ 2 (volume : Measure E)

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {M : ℝ}

theorem measurable (R r M : ℝ) (v : E) :
    MeasurableSet {ξ | r-(M+2)/R ≤ ⟪ξ,v⟫} :=
  (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

/-- A radial weight majorant reduces the sum over the tail half-planes
to a single integral, with a constant depending only on the cap width. -/
theorem weighted (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r l : ℝ} {s : Finset ι} {θ : ι → E}
      {q g : E → ℝ},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R → 1 ≤ l → l ≤ 2 →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      Integrable q → Integrable g → (∀ ξ, 0 ≤ g ξ) →
      (∀ᵐ ξ, q ξ ≤ Real.exp (π*(r^2-‖ξ‖^2)/l) * g ξ) →
      (∑ i ∈ s, ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, q ξ) ≤ C * ∫ ξ, g ξ := by
  obtain ⟨C,hC,h⟩ := DampTailCount.multiplicity hM
  refine ⟨C,hC,?_⟩
  intro ι R r l s θ q g hR hr hr' hl hl' hθ hsep hq hg hn hle
  let S (i : ι) := {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}
  have hi (i) (_ : i ∈ s) := hq.indicator (measurable R r M (θ i))
  have he : (∑ i ∈ s, ∫ ξ in S i, q ξ) = ∫ ξ, ∑ i ∈ s, (S i).indicator q ξ := by
    rw [integral_finset_sum s hi]
    exact sum_congr rfl fun i _ => (integral_indicator (measurable R r M (θ i))).symm
  rw [show (∑ i ∈ s, ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, q ξ) = _ from he,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_finset_sum s hi) (hg.const_mul C) ?_
  filter_upwards [hle] with ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h hR hr hr' hl hl' hθ hsep ξ) (hn ξ))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases hx : ξ ∈ S i
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    exact hξ
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx,zero_mul]

/-- Before normalizing by R⁴ the test spectrum has this tail bound. -/
theorem test (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r l : ℝ} {s : Finset ι} {θ : ι → E}
      {Φ : E → ℂ}, 1 ≤ R → R/2 ≤ r → r ≤ 2*R → 1 ≤ l → l ≤ 2 →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      Integrable Φ → (∀ ξ, 2*R < ‖ξ‖ → 𝓕 Φ ξ = 0) →
      (∑ i ∈ s, ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫},
        Real.exp (π*r^2/l) * ‖𝓕 Φ ξ‖^2) ≤ C * RestrictBands.weighted l Φ := by
  obtain ⟨C,hC,h⟩ := weighted hM
  refine ⟨C,hC,?_⟩
  intro ι R r l s θ Φ hR hr hr' hl hl' hθ hsep hi hs
  obtain ⟨hf,hw⟩ := RestrictBands.integrability hi hs l
  refine h hR hr hr' hl hl' hθ hsep
    ((ParsevalL1.integrable_fourier_norm_sq hi hf).const_mul _) hw (fun _ => by positivity) ?_
  filter_upwards with ξ
  rw [← mul_assoc,← Real.exp_add,← add_div,← mul_add,sub_add_cancel]

end
end SedenionicHopf.DampTailBound
