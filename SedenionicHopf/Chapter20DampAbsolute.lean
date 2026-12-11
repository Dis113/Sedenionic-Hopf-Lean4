import SedenionicHopf.DampSumLocal

/-!
# Absolute first moment on every open planar disk
-/

namespace SedenionicHopf.Chapter20DampAbsolute

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay BargmannInput
  ProjectiveHolomorphic ProjectiveMetric ProjectiveTranslation Chapter20WindowLift
  UniformProjectiveChart GaussianWindowCenter GaussianWindowNorms FourierPositive
  FourierTestMargin ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {a : SchwartzMap (Source 1) ℂ} {κ : ℝ}

/-- The finite integral form on every translated disk. -/
theorem of_bands (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (hband : ∀ C : ℝ, 0 < C → DampSum.Bands (exponent a) κ (squaredLength a) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasHolomorphicLiftAt f y) →
        IntegrableOn (fun y => |projectiveDeficit f y|) (ball z (Q^3)) →
        δ ≤ (∫ y in ball z (Q^3), |projectiveDeficit f y|) / volume.real (ball z (Q^3)) := by
  obtain ⟨c,hc,h⟩ := DampSumLocal.lower ha h0 har hsign hκ hr hband
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with d hd
  intro Q δ z f hf hi
  have hp : (fun x => z + x) ⁻¹' ball z (Q^3) = ball (0 : Source 1) (Q^3) := by
    ext x
    simp [mem_ball,dist_eq_norm]
  have ht := ((measurePreserving_add_left volume z).integrableOn_comp_preimage
    (measurableEmbedding_addLeft z)).mpr hi
  rw [hp] at ht
  have hloc := hd (fun x => f (z+x)) (fun x hx => translate_holomorphic
    (hf _ (show x ∈ (fun y => z + y) ⁻¹' ball z (Q^3) by rwa [hp])))
    (by simpa only [Function.comp_def,translate_deficit] using ht)
  unfold DampSumCenter.mean at hloc
  simp_rw [translate_deficit] at hloc
  rw [Measure.addHaar_real_ball_center volume z (Q^3),
    ← integral_ball_translate (fun x => |projectiveDeficit f x|)]
  exact hloc

/-- Holomorphy is required only on the open disk. The nonnegative
integral allows unrestricted growth near its boundary. -/
theorem extended (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : exponent a < π / (32 * κ ^ 2))
    (hband : ∀ C : ℝ, 0 < C → DampSum.Bands (exponent a) κ (squaredLength a) C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let Q := (d : ℝ)
      let δ := c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-exponent a * Q)
      ∀ (z : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ y ∈ ball z (Q^3), HasHolomorphicLiftAt f y) →
        ENNReal.ofReal δ ≤
          (∫⁻ y in ball z (Q^3), ENNReal.ofReal |projectiveDeficit f y|) /
            volume (ball z (Q^3)) := by
  obtain ⟨c,hc,h⟩ := of_bands ha h0 har hsign hκ hr hband
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with d hd hp
  intro Q δ z f hf
  have hq : 0 < Q := Nat.cast_pos.mpr hp
  by_cases htop : (∫⁻ y in ball z (Q^3), ENNReal.ofReal |projectiveDeficit f y|) = ⊤
  · rw [htop,ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]
    exact le_top
  have hcont : ContinuousOn (fun x => |projectiveDeficit f x|) (ball z (Q^3)) :=
    fun x hx => (analyticAt_projectiveDeficit (hf x hx)).continuousAt.abs.continuousWithinAt
  have hi : IntegrableOn (fun x => |projectiveDeficit f x|) (ball z (Q^3)) :=
    ⟨hcont.aestronglyMeasurable measurableSet_ball,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr htop)⟩
  have hb := ENNReal.ofReal_le_ofReal (hd z f hf hi)
  rw [ENNReal.ofReal_div_of_pos (BallAverages.volume_real_ball_pos z (pow_pos hq 3)),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _),
    measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne] at hb
  exact hb

end
end SedenionicHopf.Chapter20DampAbsolute
