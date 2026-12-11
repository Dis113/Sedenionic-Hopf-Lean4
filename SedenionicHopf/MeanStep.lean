import SedenionicHopf.MeanFrequency

/-!
# One localized step for the scalar trace

At radius at least one, both inverse powers of R in the differentiated
terms are bounded by one. Every term remains localized by the original
multiplier, so the same kernels work at the next step.
-/

namespace SedenionicHopf.MeanStep

open MeasureTheory EuclideanWirtinger MeanNorm MeanSymbol MeanMultiplier Metric
open scoped Real FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R K T b A : ℝ} {U v : Source n → ℝ}

def factor (n : ℕ) (K : ℝ) : ℝ := Fintype.card (Axis n) * (K + K)

theorem factor_nonneg (n : ℕ) (hK : 0 ≤ K) : 0 ≤ factor n K := by unfold factor; positivity

private theorem shrink {a : ℝ} {g : Source n → ℂ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Bound g A) : Bound (fun ξ => (a : ℂ) * g ξ) A := by
  have hA : 0 ≤ A := by
    obtain ⟨_,_,_,hl⟩ := h
    exact (integral_nonneg (fun _ => norm_nonneg _)).trans hl
  exact MeanAlgebra.weaken (MeanAlgebra.scale a ha h) (mul_le_of_le_one_left hA ha')

theorem step (hR : 1 ≤ R) (hk : Kernels n K R)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T))
    (ht : Bound (𝓕 (trace U v)) A)
    (h1 : ∀ u : Source n, ‖u‖ ≤ 1 → Bound (localized R (hat (D u U) v)) b)
    (h2 : ∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      Bound (localized R (hat (D u (D w U)) v)) b) :
    Bound (localized R (hat U v)) (K * A + factor n K * b) := by
  have hr := zero_lt_one.trans_le hR
  have hr' := inv_le_one_of_one_le₀ hR
  have h (i : Axis n) := MeanAlgebra.add
    (shrink (by positivity) hr'
      (MeanKernel.mul (hk.2.2.2 i) (h1 (axis i) (axis_norm i))))
    (shrink (sq_nonneg R⁻¹) (pow_le_one₀ (by positivity) hr')
      (MeanKernel.mul hk.2.2.1 (h2 (axis i) (axis i) (axis_norm i) (axis_norm i))))
  rw [funext (MeanFrequency.expand hr hU hv)]
  exact MeanAlgebra.weaken (MeanAlgebra.add (MeanKernel.mul hk.2.1 ht) (MeanAlgebra.sum h))
    (le_of_eq (by unfold factor; ring))

end
end SedenionicHopf.MeanStep
