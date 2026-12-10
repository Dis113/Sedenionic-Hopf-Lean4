import SedenionicHopf.Chapter20MeanDeficit

/-!
# Changing the center of the mean-deficit ball

Pulling local holomorphic representatives back by a translation preserves the
directional metric. The canonical chart translates as well, so the intrinsic
energy deficit and its normalized integral transform by the same translation.
-/

namespace SedenionicHopf.ProjectiveTranslation

open Set Metric MeasureTheory
open EuclideanWirtinger UniformProjectiveChart ProjectiveMetric
  DirectionalFubiniStudy HermitianTraceBound

noncomputable section

variable {n d : ℕ}

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Translation acts trivially on the source tangent direction. -/
theorem directionalMetric_translate (F : Source n → EuclideanSpace ℂ (Fin d))
    (c x u : Source n) :
    directionalMetric (fun y => F (c + y)) x u = directionalMetric F (c + x) u := by
  simp only [directionalMetric, fderiv_comp_add_left]

/-- Local holomorphic contractivity at a translated point pulls back to
local holomorphic contractivity of the translated projective map. -/
theorem translate_contractive {f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))}
    (c x : Source n) (hf : HasContractiveMetricAt f (c + x)) :
    HasContractiveMetricAt (fun y => f (c + y)) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep, hcontract⟩ := hf
  have ht : Differentiable ℂ (fun y : Source n => c + y) := differentiable_id.const_add c
  refine ⟨(fun y => c + y) ⁻¹' U, hU.preimage ht.continuous, hx, fun y => F (c + y),
    hF.comp ht.differentiableOn (fun _ h => h), fun y hy => h0 _ hy,
    fun y hy => hrep _ hy, ?_⟩
  intro u
  rw [directionalMetric_translate]
  exact hcontract u

/-- Intrinsic deficit commutes with translation of the source. -/
theorem translate_deficit (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (c x : Source n) :
    projectiveDeficit (fun y => f (c + y)) x = projectiveDeficit f (c + x) := by
  have hc : canonicalLift (fun y => f (c + y)) x =
      (fun y => canonicalLift f (c + x) (c + y)) := rfl
  simp only [projectiveDeficit, energyDensity, hc, directionalMetric_translate]

/-- Haar translation on open balls, including the empty ball. -/
theorem integral_ball_translate (g : Source n → ℝ) (c : Source n) (T : ℝ) :
    (∫ y in ball (0 : Source n) T, g (c + y)) = ∫ y in ball c T, g y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_add_left_eq_self ((ball c T).indicator g) c]
  apply integral_congr_ae
  filter_upwards with y
  have hy : c + y ∈ ball c T ↔ y ∈ ball (0 : Source n) T := by
    simp [mem_ball, dist_eq_norm]
  by_cases h : y ∈ ball (0 : Source n) T
  · simp [h, hy.mpr h]
  · simp [h, mt hy.mp h]

/-- The origin-centered lift theorem applies to the translate for every
center, with precisely the original normalized mean on that center's ball. -/
theorem translate_mean {f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))}
    (hf : ∀ x, HasContractiveMetricAt f x) (c : Source n) (T : ℝ) :
    (∀ x, HasContractiveMetricAt (fun y => f (c + y)) x) ∧
    Chapter20MeanDeficit.meanDeficit (fun y => f (c + y)) T =
      (∫ y in ball c T, projectiveDeficit f y) / volume.real (ball c T) := by
  refine ⟨fun x => translate_contractive c x (hf _), ?_⟩
  unfold Chapter20MeanDeficit.meanDeficit
  simp_rw [translate_deficit]
  rw [integral_ball_translate, Measure.addHaar_real_ball_center volume c T]

end
end SedenionicHopf.ProjectiveTranslation
