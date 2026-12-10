import SedenionicHopf.LocalMetricInterpolation
import SedenionicHopf.LocalMetricGauge
import SedenionicHopf.LocalMetricInput
import SedenionicHopf.LocalMetricScale

/-!
# Lemma 20.8: local reduction

The map needs holomorphic representatives only on the original open
ball. All three alternatives are included. The intermediate statement
allows Q and d to vary independently. For input A Q^p exp(-BQ) the
metric bound costs Q^(6n) and the logarithmic potential costs an extra
Q^4. The constants are chosen before the polynomial degree.
-/

namespace SedenionicHopf.Chapter20LocalReduction

open Set Metric Filter MeasureTheory EuclideanWirtinger ProjectiveMetric
  ProjectiveHolomorphic LocalMetricInput LocalMetricScale Chapter20NearlyFlatLift
  MetricDiscrepancy ExponentialAbsorption
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The conclusion keeps the two explicit orders separate. -/
def Controlled {n d : ℕ} (f : Source n → Projectivization ℂ (Source d))
    (Q B C : ℝ) (p : ℕ) : Prop :=
  HasGaussianLift f (Q ^ 2) (C * Q ^ (p + 6 * n + 4) * Real.exp (-B * Q)) ∧
  ∀ x ∈ ball (0 : Source n) (Q ^ 2), hs f x ≤ C * Q ^ (p + 6 * n) * Real.exp (-B * Q)

private theorem abs_integral {n d : ℕ} {U : Set (Source n)} (hu : MeasurableSet U)
    {f : Source n → Projectivization ℂ (Source d)} (hf : ∀ z ∈ U, HasHolomorphicLiftAt f z)
    {g : Source n → ℝ} (hi : IntegrableOn g U) (h : ∀ z ∈ U, |projectiveDeficit f z| ≤ g z) :
    IntegrableOn (fun z => |projectiveDeficit f z|) U ∧
    (∫ z in U, |projectiveDeficit f z|) ≤ ∫ z in U, g z := by
  have hc : ContinuousOn (fun z => |projectiveDeficit f z|) U :=
    fun z hz => (analyticAt_projectiveDeficit (hf z hz)).continuousAt.abs.continuousWithinAt
  have hi' : IntegrableOn (fun z => |projectiveDeficit f z|) U := by
    refine hi.mono' (hc.aestronglyMeasurable hu) ?_
    filter_upwards [ae_restrict_mem hu] with z hz
    simpa only [Real.norm_eq_abs, abs_abs] using h z hz
  exact ⟨hi', setIntegral_mono_on hi' hi hu h⟩

private theorem finish {n d : ℕ} [NeZero n] {f : Source n → Projectivization ℂ (Source d)}
    {A B C K Q : ℝ} {p : ℕ} (hQ : 2 ≤ Q)
    (h1 : 32 * π * ((2 : ℝ) ^ n - 1) * K * n * A ≤ C)
    (h2 : 4 * (n : ℝ) * K * n * A ≤ C)
    (hl : HasGaussianLift f (Q ^ 2) (32 * π * ((2 : ℝ) ^ n - 1) * (Q ^ 2) ^ 2 *
      (K * Q ^ (6 * n) * (n * (A * Q ^ p * Real.exp (-B * Q))))))
    (hm : ∀ x ∈ ball (0 : Source n) (Q ^ 2), hs f x ≤
      4 * (n : ℝ) * (K * Q ^ (6 * n) * (n * (A * Q ^ p * Real.exp (-B * Q))))) :
    Controlled f Q B C p := by
  have hQ' : 0 < Q := by linarith
  obtain ⟨G,hG,h0,hrep,hv⟩ := hl
  refine ⟨⟨G,hG,h0,hrep,fun z hz => (hv z hz).trans ?_⟩, fun z hz => (hm z hz).trans ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg hQ'.le (p + 6 * n + 4))) (Real.exp_pos _).le)
    rw [pow_add, pow_add]
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ'.le (p + 6 * n))) (Real.exp_pos _).le)
    rw [pow_add]
    ring

/-- Local reduction with a real scale parameter independent of d. -/
theorem uniform (n : ℕ) [NeZero n] (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source n → Projectivization ℂ (Source d)),
      let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → Hypothesis f U (A * Q ^ p * Real.exp (-B * Q)) →
      Controlled f Q B C p := by
  let a := max 1 A
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  obtain ⟨δ,L,hδ,hL,hbound⟩ := LocalMetricBound.uniform n
  obtain ⟨K,hK,hinterp⟩ := LocalMetricInterpolation.uniform n hB hL
  let C := max (32 * π * ((2 : ℝ) ^ n - 1) * K * n * a) (4 * (n : ℝ) * K * n * a)
  refine ⟨C,lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro p
  filter_upwards [small_integral n ha hB hδ p] with Q hsmall
  obtain ⟨hQ,htotal⟩ := hsmall
  have hQ1 : 1 ≤ Q := by linarith
  have hQ' := zero_lt_one.trans_le hQ1
  intro d f U hf h
  let η := a * Q ^ p * Real.exp (-B * Q)
  have hη : 0 < η := by unfold η; positivity
  have hle : A * Q ^ p * Real.exp (-B * Q) ≤ η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 A)
      (by positivity)) (Real.exp_pos _).le
  have hη' : Real.exp (-B * Q) ≤ n * η :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ hQ1 (n := p)))).trans (le_mul_of_one_le_left hη.le hn)
  have h' : Hypothesis f U η := by
    rcases h with ⟨hi,hm⟩ | ⟨hi,hm,hc⟩
    · exact Or.inl ⟨hi,hm.trans hle⟩
    · exact Or.inr ⟨hi,hm.trans hle,hc⟩
  obtain ⟨g,hg,hi,he,hdom,hmean⟩ := majorant measurableSet_ball measure_ball_lt_top
    (volume_pos hQ) hf hη.le h'
  obtain ⟨hi',he'⟩ := abs_integral measurableSet_ball hf hi he
  have hm := hbound hQ hf hi' (he'.trans (htotal g hmean))
  have hdir := hinterp hQ hη' f g hf hg hi hdom hmean
  obtain ⟨hlift,hmetric⟩ := LocalMetricGauge.controlled_lift (T := Q ^ 2)
    (by positivity) (by positivity : 0 ≤ K * Q ^ (6 * n) * (n * η)) hf
      (fun x hx => hdir x hx (hm x hx))
  exact finish (A := a) (K := K) hQ (le_max_left _ _) (le_max_right _ _) hlift hmetric

/-- **Lemma 20.8.** All three input regimes, on the actual expanding
ball with Q = d^(1/n). No initial lift, pointwise bound or monotonicity
formula is supplied as a hypothesis. -/
theorem lemma_20_8 (n : ℕ) [NeZero n] (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let U := ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * Q ^ 2)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → Hypothesis f U (A * Q ^ p * Real.exp (-B * Q)) →
      Controlled f Q B C p := by
  obtain ⟨C,hC,h⟩ := uniform n A hB
  refine ⟨C,hC,fun p => ?_⟩
  filter_upwards [(tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))).eventually
    (h p)] with d hd
  exact fun f => hd f

end
end SedenionicHopf.Chapter20LocalReduction
