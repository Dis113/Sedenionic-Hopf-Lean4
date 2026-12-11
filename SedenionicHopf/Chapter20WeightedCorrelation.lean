import SedenionicHopf.Chapter20Patch
import SedenionicHopf.PatchAverage

/-!
# The weighted correlation estimate in the proof of equation dual33

The endpoint product has the maximum norm. Its radius-R balls are exactly
products of two radius-R balls. Averaging the patch estimate over their
centers controls the required polynomial weight in midpoint coordinates.
-/

namespace SedenionicHopf.Chapter20WeightedCorrelation

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchWeight
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

variable {R B μ : ℝ} {m : ℕ}

/-- The spatial weight in the first integral of the argument for dual33. -/
def spatial (m : ℕ) (R : ℝ) (z x h : Source n) : ℝ :=
  ((1 + (‖z - x‖ + ‖h‖) / R) ^ (2 * m))⁻¹

private theorem endpoints (z x y : Source n) :
    ‖(x,y) - (z,z)‖ ≤ ‖z - (1 / 2 : ℝ) • (x + y)‖ + ‖x - y‖ := by
  let t := (1 / 2 : ℝ) • (x + y)
  have hx : ‖x - t‖ ≤ ‖x - y‖ := by
    rw [show x - t = (1 / 2 : ℝ) • (x - y) by unfold t; module, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have hy : ‖y - t‖ ≤ ‖x - y‖ := by
    rw [show y - t = (1 / 2 : ℝ) • (y - x) by unfold t; module, norm_smul, norm_sub_rev y]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  change max ‖x - z‖ ‖y - z‖ ≤ ‖z - t‖ + ‖x - y‖
  rw [norm_sub_rev z, add_comm]
  exact max_le ((norm_sub_le_norm_sub_add_norm_sub _ t _).trans (add_le_add hx le_rfl))
    ((norm_sub_le_norm_sub_add_norm_sub _ t _).trans (add_le_add hy le_rfl))

theorem spatial_le (m : ℕ) (hR : 0 < R) (z x y : Source n) :
    spatial m R z ((1 / 2 : ℝ) • (x + y)) (x - y) ≤
      weight (2 * m) R (z,z) (x,y) := by
  unfold spatial weight
  apply inv_anti₀ (by positivity)
  gcongr
  exact endpoints z x y

theorem comparison {lam : ℝ} {F : Source n → Fin d → ℂ} (hF : Continuous F)
    (hb : Integrable (density lam F)) (m : ℕ) (hR : 0 < R) (z : Source n) :
    (∫ h, ∫ x, ‖correlation (ComplexStructure.canonical n) lam F h x‖ ^ 2 *
      spatial m R z x h) ≤
    ∫ p : Source n × Source n, traceOverlap lam F p.1 p.2 *
      weight (2 * m) R (z,z) p ∂volume.prod volume := by
  let q (x y : Source n) :=
    traceOverlap lam F x y * spatial m R z ((1 / 2 : ℝ) • (x + y)) (x - y)
  have hi := integrable_traceOverlap lam hF hb
  have htop : Integrable (fun p : Source n × Source n =>
      traceOverlap lam F p.1 p.2 * weight (2 * m) R (z,z) p) (volume.prod volume) := by
    refine hi.mono' ((continuous_traceOverlap lam hF).mul
      (continuous_weight (2 * m) hR (z,z))).aestronglyMeasurable ?_
    filter_upwards with p
    have hp := traceOverlap_nonneg lam F p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg hp (PatchWeight.nonneg _ hR _ _))]
    exact mul_le_of_le_one_right hp (PatchWeight.le_one _ hR _ _)
  have hle (p : Source n × Source n) :
      q p.1 p.2 ≤ traceOverlap lam F p.1 p.2 * weight (2 * m) R (z,z) p :=
    mul_le_mul_of_nonneg_left (spatial_le m hR z p.1 p.2) (traceOverlap_nonneg _ _ _ _)
  have hc : Continuous (fun p : Source n × Source n => q p.1 p.2) := by
    refine (continuous_traceOverlap lam hF).mul ?_
    unfold spatial
    apply Continuous.inv₀ (by fun_prop)
    intro p
    positivity
  have hq : Integrable (fun p : Source n × Source n => q p.1 p.2) (volume.prod volume) := by
    refine htop.mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    have hp : 0 ≤ q p.1 p.2 := mul_nonneg (traceOverlap_nonneg _ _ _ _) (by
      unfold spatial; positivity)
    rw [Real.norm_of_nonneg hp]
    exact hle p
  refine le_trans ?_ (integral_mono hq htop hle)
  rw [← integral_midpoint_eq (q := q) hq]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with h
  apply integral_congr_ae
  filter_upwards with x
  rw [correlation_norm_sq]
  unfold q
  rw [show (1 / 2 : ℝ) • ((x + (1 / 2 : ℝ) • h) + (x - (1 / 2 : ℝ) • h)) = x by module,
    show x + (1 / 2 : ℝ) • h - (x - (1 / 2 : ℝ) • h) = h by module]

/-- The first of the two weighted estimates, uniformly in z and d. -/
theorem weighted (n : ℕ) (hm : 2 * n < m) (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      let lam := 1 + (width κ Q ^ 2)⁻¹
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ z : Source n, (∫ h, ∫ x,
        ‖correlation (ComplexStructure.canonical n) lam (field (Q ^ 2) G) h x‖ ^ 2 *
          spatial m R z x h) ≤ L * R ^ (2 * n) := by
  have hdim : Module.finrank ℝ (Source n × Source n) < 2 * m := by
    rw [Module.finrank_prod, BargmannInput.dim]; omega
  letI : Measure.IsAddHaarMeasure ((volume : Measure (Source n)).prod (volume : Measure (Source n))) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Source n)) (volume : Measure (Source n))
  obtain ⟨D,hD,hw⟩ := PatchAverage.weighted
    ((volume : Measure (Source n)).prod (volume : Measure (Source n))) hdim
  obtain ⟨K,hK,hp⟩ := Chapter20Patch.patch33 n hB hκ hμ C 1 p
  refine ⟨D * K, by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (0 : ℝ),
    ExponentialAbsorption.eventually_pow_mul_exp_le C p hB] with Q hs hQ hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R lam hg z
  have hR : 0 < R := by unfold R; positivity
  have hl : 0 < lam := by unfold lam; positivity
  let F := field (Q ^ 2) G
  have hi := BargmannInput.integrable hg hε
  have hF : Continuous F := BargmannLift.continuous_lift (ComplexStructure.canonical n) hi
  have hb : Integrable (density lam F) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl hi
  have hf := integrable_traceOverlap lam hF hb
  have hball (v : Source n × Source n) :
      (∫ u in ball v R, traceOverlap lam F u.1 u.2 ∂volume.prod volume) ≤ K * R ^ (2 * n) := by
    rcases v with ⟨x,y⟩
    rw [← ball_prod_same]
    simpa only [one_mul] using (hs hg x y).1
  refine (comparison hF hb m hR z).trans ?_
  rw [mul_assoc]
  exact hw hR (by positivity) _ hf (fun u => traceOverlap_nonneg _ _ _ _) hball (z,z)

end
end SedenionicHopf.Chapter20WeightedCorrelation
