import SedenionicHopf.PatchMatrix
import SedenionicHopf.PatchSchur

/-!
# The operator and trace bounds from a single Bessel inequality
-/

namespace SedenionicHopf.PatchIntegral

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchVectors PatchMatrix
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

variable {r A M : ℝ}

/-- Integrate the square of the Gram kernel over two patches. The Bessel
bound is only used on the second ball. -/
theorem pair (u : Source n → Source d) (hu : Continuous u) (z w : Source n) (hA : 0 ≤ A)
    (hM : ∀ x, ‖u x‖ ≤ M)
    (hb : ∀ v, (∫ y in ball w r, ‖⟪u y, v⟫_ℂ‖ ^ 2) ≤ A * ‖v‖ ^ 2) :
    (∫ p in (ball z r) ×ˢ (ball w r), ‖⟪u p.1, u p.2⟫_ℂ‖ ^ 2 ∂volume.prod volume) ≤
      volume.real (ball z r) * (A * M ^ 2) := by
  let f (p : Source n × Source n) := ‖⟪u p.1, u p.2⟫_ℂ‖ ^ 2
  have hc : Continuous f := ((hu.comp continuous_fst).inner (hu.comp continuous_snd)).norm.pow 2
  have hi : Integrable f ((volume.restrict (ball z r)).prod (volume.restrict (ball w r))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall z r).prod (isCompact_closedBall w r))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hk : IntegrableOn (fun _ : Source n => A * M ^ 2) (ball z r) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  rw [← Measure.prod_restrict, integral_prod f hi]
  calc
    _ ≤ ∫ _x in ball z r, A * M ^ 2 := by
      refine setIntegral_mono_on hi.integral_prod_left hk measurableSet_ball ?_
      intro x _
      change (∫ y in ball w r, ‖⟪u x, u y⟫_ℂ‖ ^ 2) ≤ _
      simp_rw [norm_inner_symm (u x)]
      exact (hb (u x)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) hA)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- Both estimates for the actual matrix of the lift, on arbitrary balls. -/
theorem estimates (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (hA : 0 ≤ A)
    (hb : ∀ (z : Source n) (v : Source d),
      (∫ x in ball z r, ‖⟪vector T S G x, v⟫_ℂ‖ ^ 2) ≤ A * ‖v‖ ^ 2)
    (z w : Source n) :
    (∫ p in (ball z r) ×ˢ (ball w r),
      traceOverlap (1 + (S ^ 2)⁻¹) (field T G) p.1 p.2 ∂volume.prod volume) ≤
      volume.real (ball z r) * (A * (2 ^ n * 2) ^ 2) ∧
    ‖∫ x in ball z r, operator (1 + (S ^ 2)⁻¹) (field T G) x‖ ≤ A := by
  have hu := continuous_vector S hg hε
  constructor
  · simp_rw [overlap_eq]
    exact pair _ hu z w hA (uniform_norm S hg hε) (hb w)
  · simp_rw [operator_eq]
    exact PatchSchur.norm_le _ hu z r hA (hb z)

end
end SedenionicHopf.PatchIntegral
