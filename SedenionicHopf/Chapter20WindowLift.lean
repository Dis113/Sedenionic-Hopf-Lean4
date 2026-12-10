import SedenionicHopf.Chapter20LocalReduction
import SedenionicHopf.GaussianWindowCenter
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# From a global metric error to the centered lift

The same center realizes the sharp Gaussian integral estimate and the
local reduction of Lemma 20.8. In the scalar and contractive cases Jensen
allows any real exponent at least one.
-/

namespace SedenionicHopf.Chapter20WindowLift

open Set Metric Filter MeasureTheory EuclideanWirtinger ProjectiveMetric
  ProjectiveHolomorphic UniformProjectiveChart ProjectiveTranslation
  MetricDiscrepancy Chapter20LocalReduction GaussianWindowCenter GaussianWindowNorms
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)}
  {c x : Source n} {h : Source n → ℝ} {p r : ℝ}

theorem translate_holomorphic (hf : HasHolomorphicLiftAt f (c + x)) :
    HasHolomorphicLiftAt (fun y => f (c + y)) x := by
  obtain ⟨U,hU,hx,F,hF,h0,hrep⟩ := hf
  have ht : Differentiable ℂ (fun y : Source n => c + y) := differentiable_id.const_add c
  exact ⟨(fun y => c + y) ⁻¹' U, hU.preimage ht.continuous, hx, fun y => F (c + y),
    hF.comp ht.differentiableOn (fun _ h => h), fun y hy => h0 _ hy, fun y hy => hrep _ hy⟩

private theorem twice_re (hf : HasHolomorphicLiftAt f x) (u w : Source n) :
    2 * (form f x u w).re =
      (form f x (u + w) (u + w)).re - (form f x u u).re - (form f x w w).re := by
  have hadd (v : Source n) : form f x (u + w) v = form f x u v + form f x w v := by
    rw [form_conj_symm hf, map_add, map_add, ← form_conj_symm hf, ← form_conj_symm hf]
  rw [hadd, map_add, map_add, form_conj_symm hf w u]
  simp only [Complex.add_re, Complex.conj_re]
  ring

/-- The intrinsic matrix discrepancy commutes with translation. -/
theorem translate_hs (hf : HasHolomorphicLiftAt f (c + x)) :
    hs (fun y => f (c + y)) x = hs f (c + x) := by
  let g := fun y => f (c + y)
  have hg : HasHolomorphicLiftAt g x := translate_holomorphic hf
  have hd (u : Source n) : form g x u u = form f (c + x) u u := by
    rw [form_self hg, form_self hf]
    have he : projectiveDirectionalMetric g x u = projectiveDirectionalMetric f (c + x) u :=
      directionalMetric_translate (canonicalLift f (c + x)) c x u
    rw [he]
  have hr (u w : Source n) : (form g x u w).re = (form f (c + x) u w).re := by
    apply (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0))
    rw [twice_re hg, twice_re hf, hd, hd, hd]
  have he (u w : Source n) : form g x u w = form f (c + x) u w := by
    refine Complex.ext (hr u w) ?_
    simpa only [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_inj] using hr u (Complex.I • w)
  change hs g x = _
  simp only [hs, he]

private theorem mean_le_pMean (hr : 0 < r) (hp : 1 ≤ p)
    (hc : ContinuousOn h (ball 0 r)) (h0 : ∀ z, 0 ≤ h z)
    (hi : IntegrableOn (fun z => h z ^ p) (ball (0 : Source n) r)) :
    IntegrableOn h (ball 0 r) ∧
      (∫ z in ball 0 r, h z) / volume.real (ball (0 : Source n) r) ≤ pMean h p r := by
  have hp' := zero_lt_one.trans_le hp
  have h1 : IntegrableOn h (ball 0 r) := by
    have hconst : Integrable (fun _ => (1 : ℝ)) (volume.restrict (ball (0 : Source n) r)) :=
      integrableOn_const.mpr (.inr measure_ball_lt_top)
    apply (Integrable.add hi hconst).mono' (hc.aestronglyMeasurable measurableSet_ball)
    exact Eventually.of_forall fun z => by
      change ‖h z‖ ≤ h z ^ p + 1
      rw [Real.norm_of_nonneg (h0 z)]
      rcases le_total (h z) 1 with hz|hz
      · exact hz.trans (le_add_of_nonneg_left (Real.rpow_nonneg (h0 z) _))
      · exact (Real.self_le_rpow_of_one_le hz hp).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨h1,(Real.le_rpow_inv_iff_of_pos
    (div_nonneg (integral_nonneg h0) measureReal_nonneg)
    (div_nonneg (integral_nonneg fun z => Real.rpow_nonneg (h0 z) p)
      measureReal_nonneg) hp').mpr ?_⟩
  have hJ := (convexOn_rpow hp).map_set_average_le
    (Real.continuous_rpow_const hp'.le).continuousOn isClosed_Ici
    (measure_ball_pos volume (0 : Source n) hr).ne' measure_ball_lt_top.ne
    (Eventually.of_forall fun z => h0 z) h1 hi
  simpa only [setAverage_eq, smul_eq_mul, div_eq_inv_mul] using hJ

/-- The quadratic metric input, or the absolute scalar deficit for a
contractive map or a one-dimensional source. -/
def Input (f : Source n → Projectivization ℂ (Source d)) (U : Set (Source n))
    (h : Source n → ℝ) (p : ℝ) : Prop :=
  (p = 2 ∧ h = hs f) ∨
  (h = (fun z => |projectiveDeficit f z|) ∧
    ((∀ z ∈ U, HasContractiveMetricAt f z) ∨ n = 1))

theorem Input.nonneg {U : Set (Source n)} (hi : Input f U h p) (z : Source n) :
    0 ≤ h z := by
  rcases hi with ⟨_,rfl⟩ | ⟨rfl,_⟩
  · exact hs_nonneg _ _
  · exact abs_nonneg _

/-- Convert the normalized local p-mean bound into precisely the input
required by Lemma 20.8, pulling back the projective map to the center. -/
theorem Input.local_hypothesis {U : Set (Source n)} {η : ℝ}
    (hin : Input f U h p) (hr : 0 < r) (hp : 1 ≤ p)
    (hf : ∀ z ∈ U, HasHolomorphicLiftAt f z)
    (hsub : ∀ y ∈ ball (0 : Source n) r, c + y ∈ U)
    (hi : IntegrableOn (fun y => h (c + y) ^ p) (ball (0 : Source n) r))
    (hm : pMean (fun y => h (c + y)) p r ≤ η) :
    LocalMetricInput.Hypothesis (fun y => f (c + y)) (ball 0 r) η := by
  rcases hin with ⟨rfl,rfl⟩ | ⟨rfl,hc⟩
  · have he : EqOn (fun y => hs f (c + y) ^ (2 : ℝ))
        (fun y => hs (fun z => f (c + z)) y ^ 2) (ball (0 : Source n) r) := by
      intro y hy
      simp only [translate_hs (hf _ (hsub y hy)), Real.rpow_two]
    refine Or.inl ⟨hi.congr_fun he measurableSet_ball, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_ball he, Real.sqrt_eq_rpow, one_div]
    exact hm
  · have hcont : ContinuousOn (fun y => |projectiveDeficit f (c + y)|) (ball 0 r) := by
      intro y hy
      have ht : ContinuousAt (fun z => c + z) y := (continuous_const.add continuous_id).continuousAt
      exact ((analyticAt_projectiveDeficit (hf _ (hsub y hy))).continuousAt.comp ht).abs.continuousWithinAt
    obtain ⟨h1,hmean⟩ := mean_le_pMean hr hp hcont (fun _ => abs_nonneg _) hi
    right
    simp only [translate_deficit]
    refine ⟨h1, hmean.trans hm, hc.imp_left ?_⟩
    exact fun hcontract y hy => translate_contractive c y (hcontract _ (hsub y hy))

/-- The admissibility and both estimates for one and the same center.
The factor (2 / p)^n is retained in the weighted bound. -/
structure Window (h : Source n → ℝ) (p Q S : ℝ) (c : Source n) : Prop where
  mem : c ∈ ball (0 : Source n) (Q ^ 3 - 20 * Real.sqrt (n : ℝ) * Q ^ 2)
  interior : closedBall c (20 * Real.sqrt (n : ℝ) * Q ^ 2) ⊆ ball 0 (Q ^ 3)
  integrable : IntegrableOn (fun y => h (c + y) ^ p)
    (ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2))
  weighted_integrable : IntegrableOn (fun y => W S y ^ p * h (c + y) ^ p)
    (ball (0 : Source n) (Q ^ 2))
  weighted : (∫ y in ball (0 : Source n) (Q ^ 2), W S y ^ p * h (c + y) ^ p) ≤
    (1 + 80 * n * Real.sqrt (n : ℝ) / Q) * ((2 / p) ^ n * (S ^ 2 / 2) ^ n) *
      pMean h p (Q ^ 3) ^ p
  local_mean : pMean (fun y => h (c + y)) p (20 * Real.sqrt (n : ℝ) * Q ^ 2) ≤
    (Q / (20 * Real.sqrt (n : ℝ))) ^ (2 * n) * pMean h p (Q ^ 3)

/-- Apply Lemma 20.8 at a Gaussian center. The constant and the scale
threshold are independent of the target dimension, width and exponent. -/
theorem uniform (n : ℕ) [NeZero n] (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)) {h : Source n → ℝ} {p S : ℝ},
      let U := ball (0 : Source n) (Q ^ 3)
      0 < S → 1 ≤ p → (∀ z ∈ U, HasHolomorphicLiftAt f z) → Input f U h p →
      IntegrableOn (fun z => h z ^ p) U → pMean h p (Q ^ 3) ≤ A * Q ^ k * Real.exp (-B * Q) →
      ∃ c, Window h p Q S c ∧ Controlled (fun y => f (c + y)) Q B C (k + 2 * n) := by
  obtain ⟨C,hC,hred⟩ := Chapter20LocalReduction.uniform n A hB
  refine ⟨C,hC,fun k => ?_⟩
  filter_upwards [eventually_ge_atTop (80 * n * Real.sqrt (n : ℝ)),
    hred (k + 2 * n)] with Q hQ hlocal
  intro d f h p S U hS hp hf hin hi hmean
  obtain ⟨c,hc,hsub,hint,hwint,hweighted,hm⟩ := choose_center hQ hS hp
    (fun z _ => hin.nonneg z) hi
  refine ⟨c,⟨hc,hsub,hint,hwint,hweighted,hm⟩,?_⟩
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hq := (WindowVolumeRatio.ratio_le hQ).1
  have hr : 0 < 20 * Real.sqrt (n : ℝ) * Q ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos hq)
  have hmem (y : Source n) (hy : y ∈ ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)) :
      c + y ∈ U := hsub (by simpa [mem_closedBall,dist_eq_norm] using (mem_ball_zero_iff.mp hy).le)
  apply hlocal _ (fun y hy => translate_holomorphic (hf _ (hmem y hy)))
  refine hin.local_hypothesis hr hp hf hmem hint (hm.trans ?_)
  have hE : 0 ≤ pMean h p (Q ^ 3) := Real.rpow_nonneg (div_nonneg
    (integral_nonneg fun z => Real.rpow_nonneg (hin.nonneg z) p) measureReal_nonneg) _
  have hdiv : Q / (20 * Real.sqrt (n : ℝ)) ≤ Q :=
    div_le_self hq.le (by linarith)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv (2 * n))
    hmean hE (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end
end SedenionicHopf.Chapter20WindowLift
