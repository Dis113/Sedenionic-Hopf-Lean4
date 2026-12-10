import SedenionicHopf.Chapter20WindowLift

/-!
# The local quadratic bound on every open ball

Holomorphy on an open ball need not give control up to its boundary.
Use the extended nonnegative integral so the statement also covers
maps whose quadratic error is infinite.
-/

namespace SedenionicHopf.QuadraticBall

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy Chapter20WindowLift
open scoped ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {r δ : ℝ}

/-- The quadratic error of a projective map on an arbitrary ball. -/
def rms (f : Source n → Projectivization ℂ (Source d)) (c : Source n) (r : ℝ) : ℝ≥0∞ :=
  ((∫⁻ x in ball c r, ENNReal.ofReal (hs f x ^ 2)) / volume (ball c r)) ^ (1 / 2 : ℝ)

/-- On the integrable domain this is the ordinary real root mean square. -/
theorem rms_eq_of_integrable {f : Source n → Projectivization ℂ (Source d)} {c : Source n}
    (hr : 0 < r) (hi : IntegrableOn (fun x => hs f x ^ 2) (ball c r)) :
    rms f c r = ENNReal.ofReal
      (Real.sqrt ((∫ x in ball c r, hs f x ^ 2) / volume.real (ball c r))) := by
  have hn : 0 ≤ (∫ x in ball c r, hs f x ^ 2) / volume.real (ball c r) :=
    div_nonneg (integral_nonneg (fun x => sq_nonneg _)) measureReal_nonneg
  rw [rms, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hn (by norm_num),
    ENNReal.ofReal_div_of_pos (BallAverages.volume_real_ball_pos c hr),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _),
    measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- A bound for integrable errors at the origin yields the same constant
for all centers with no separate integrability assumption. -/
theorem lower (hr : 0 < r)
    (hloc : ∀ f : Source n → Projectivization ℂ (Source d),
      let U := ball (0 : Source n) r
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      δ ≤ Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U))
    (f : Source n → Projectivization ℂ (Source d)) (c : Source n)
    (hf : ∀ z ∈ ball c r, HasHolomorphicLiftAt f z) :
    ENNReal.ofReal δ ≤ rms f c r := by
  by_cases htop : (∫⁻ x in ball c r, ENNReal.ofReal (hs f x ^ 2)) = ⊤
  · rw [rms, htop, ENNReal.top_div_of_ne_top measure_ball_lt_top.ne,
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_top
  have hi : IntegrableOn (fun x => hs f x ^ 2) (ball c r) :=
    ⟨((continuousOn_hs hf).pow 2).aestronglyMeasurable measurableSet_ball,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr htop)⟩
  have hp : (fun x => c + x) ⁻¹' ball c r = ball (0 : Source n) r := by
    ext x
    simp [mem_ball, dist_eq_norm]
  have ht := ((measurePreserving_add_left volume c).integrableOn_comp_preimage
    (measurableEmbedding_addLeft c)).mpr hi
  rw [hp] at ht
  let g := fun x => f (c + x)
  have hm (x) (hx : x ∈ ball (0 : Source n) r) : HasHolomorphicLiftAt f (c + x) :=
    hf _ (show x ∈ (fun y => c + y) ⁻¹' ball c r by rwa [hp])
  have he : Set.EqOn (fun x => hs f (c + x) ^ 2) (fun x => hs g x ^ 2) (ball 0 r) :=
    fun x hx => by simp only [g, translate_hs (hm x hx)]
  have h := hloc g (fun x hx => translate_holomorphic (hm x hx))
    (ht.congr_fun he measurableSet_ball)
  dsimp only at h
  rw [← setIntegral_congr_fun measurableSet_ball he] at h
  rw [rms_eq_of_integrable hr hi, Measure.addHaar_real_ball_center volume c r,
    ← ProjectiveTranslation.integral_ball_translate (fun x => hs f x ^ 2)]
  exact ENNReal.ofReal_le_ofReal h

end
end SedenionicHopf.QuadraticBall
