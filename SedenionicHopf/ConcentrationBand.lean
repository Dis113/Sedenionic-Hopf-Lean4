import SedenionicHopf.ConcentrationDensity
import SedenionicHopf.ShellScales
import SedenionicHopf.QuadraticBall

/-!
# Translated maps and shrinking frequency bands in Corollary 20.12

A finite upper bound on the extended quadratic error gives integrability
on the whole ball. Translation then supplies the hypotheses for centering.
The uniform estimate for bands implies convergence for varying widths.
-/

namespace SedenionicHopf.ConcentrationBand

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic
  MetricDiscrepancy Chapter20WindowLift ConcentrationDensity ExponentialAbsorption
open scoped ENNReal Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Transfer a finite bound on the extended quadratic error to the
ordinary root mean square on the translated ball. -/
theorem near_translate {n d : ℕ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (f : Source n → Projectivization ℂ (Source d)) (c : Source n)
    (hf : ∀ x ∈ ball c r, HasHolomorphicLiftAt f x)
    (he : QuadraticBall.rms f c r ≤ ENNReal.ofReal M) :
    let g := fun y => f (c + y)
    let U := ball (0 : Source n) r
    (∀ x ∈ U, HasHolomorphicLiftAt g x) ∧ IntegrableOn (fun x => hs g x ^ 2) U ∧
      Real.sqrt ((∫ x in U, hs g x ^ 2) / volume.real U) ≤ M := by
  intro g U
  have ht : (∫⁻ x in ball c r, ENNReal.ofReal (hs f x ^ 2)) ≠ ⊤ := by
    intro h
    rw [QuadraticBall.rms, h, ENNReal.top_div_of_ne_top measure_ball_lt_top.ne,
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at he
    exact ENNReal.ofReal_ne_top (top_unique he)
  have hi : IntegrableOn (fun x => hs f x ^ 2) (ball c r) :=
    ⟨((continuousOn_hs hf).pow 2).aestronglyMeasurable measurableSet_ball,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr
        (lt_top_iff_ne_top.mpr ht)⟩
  have hp : (fun x => c + x) ⁻¹' ball c r = U := by
    ext x
    simp [U, mem_ball, dist_eq_norm]
  have hi' := ((measurePreserving_add_left volume c).integrableOn_comp_preimage
    (measurableEmbedding_addLeft c)).mpr hi
  rw [hp] at hi'
  have hm (x) (hx : x ∈ U) : HasHolomorphicLiftAt f (c + x) :=
    hf _ (show x ∈ (fun y => c + y) ⁻¹' ball c r by rwa [hp])
  have heq : Set.EqOn (fun x => hs f (c + x) ^ 2) (fun x => hs g x ^ 2) U :=
    fun x hx => by simp only [g, translate_hs (hm x hx)]
  refine ⟨fun x hx => translate_holomorphic (hm x hx),
    hi'.congr_fun heq measurableSet_ball, ?_⟩
  rw [QuadraticBall.rms_eq_of_integrable hr hi, ENNReal.ofReal_le_ofReal_iff hM,
    Measure.addHaar_real_ball_center volume c r,
    ← ProjectiveTranslation.integral_ball_translate (fun x => hs f x ^ 2)] at he
  rw [← setIntegral_congr_fun measurableSet_ball heq]
  exact he

/-- The band mass tends to one whenever the squared width dominates
the sum of the excess and the inverse dimension scale. -/
theorem tendsto_band {n : ℕ} [NeZero n] (T S R E z δ η : ℕ → ℝ)
    (G : ∀ d : ℕ, Source n → Source d) {C : ℝ}
    (hbound : ∀ᶠ d : ℕ in atTop, ∀ e : ℝ, 0 < e → e ≤ 1 →
      |band (T d) (S d) (R d) (E d) (z d) e (G d) - 1| ≤
        C * (δ d + (dimensionScale n d)⁻¹) / e ^ 2)
    (hratio : Tendsto (fun d => (η d) ^ 2 / (δ d + (dimensionScale n d)⁻¹))
      atTop atTop)
    (hη : ∀ᶠ d : ℕ in atTop, 0 < η d ∧ η d ≤ 1) :
    Tendsto (fun d => band (T d) (S d) (R d) (E d) (z d) (η d) (G d))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun d => C * (δ d + (dimensionScale n d)⁻¹) / (η d) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div, mul_div_assoc, mul_zero] using
      (tendsto_inv_atTop_zero.comp hratio).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound, hη, ht.eventually (gt_mem_nhds hε)] with d hb hη' hd
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb _ hη'.1 hη'.2) hd

end
end SedenionicHopf.ConcentrationBand
