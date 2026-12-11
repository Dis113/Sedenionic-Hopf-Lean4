import SedenionicHopf.OuterPair
import SedenionicHopf.OuterCapPacket

/-!
# Averaged energy for the angular correction (corr34)
-/

namespace SedenionicHopf.OuterCorrection

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterPair OuterTail OuterProjection OuterProjectionFourier Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def tubes (s : Finset ℕ) (R : ℝ) (a : ℕ → L²) (θ : ℕ → E) (x : E) :=
  ∑ i ∈ s, tubeEnergy R (a i) (θ i) x

def bound (C W X : ℝ) := C * (Real.sqrt (mass * W) * Real.sqrt (24 * (mass * X)))

variable {M L : ℝ} {χ : E → ℝ}

/-- Control the projected square function before multiplication by the
Lipschitz constant 2. This gives the mean square bound with factor 4
for the actual exponential corrections. -/
theorem corr34 (hM : 0 ≤ M) (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R r p A X W : ℝ} {s : Finset ℕ} {θ : ℕ → E} {a : ℕ → L²} {f : L²},
      1 ≤ R → 0 < A → 1 ≤ p → Bound volume (power p A f) X →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      Bound volume (fun x => tubes s R a θ x ^ 2) W →
      ∃ Z : E → ℝ, Bound (gamma R) Z (bound C W X) ∧
        ∀ᵐ y ∂gamma R, ∀ g : L², (∀ᵐ x, g x = (H R A f (y,x) : ℂ)) →
          Bound volume (costEnergy s (fun x => χ (scaled R y x)) a
            (fun i => project (θ i) g)) (Z y) := by
  obtain ⟨C,hC,hb⟩ := OuterCapPacket.weighted hM hm hχ
  refine ⟨C,hC,?_⟩
  intro R r p A X W s θ a f hR hA hp hi ht ha hw
  have hn (x) : 0 ≤ tubes s R a θ x := sum_nonneg fun _ _ => tube_nonneg hR _ _ _
  have hk := OuterBudget.correction (zero_lt_one.trans_le hR) hA hp
    (Lp.stronglyMeasurable f).measurable hi hn hw
  refine ⟨_,scale hC.le (average hk),?_⟩
  filter_upwards [hk.1.prod_right_ae] with y hy
  intro g hg
  let B i := tubeEnergy R (a i) (θ i)
  let F i x := bracket R y x ^ 12 * B i x * H R A f (y,x) ^ 2
  have hf (i : ℕ) (hi : i ∈ s) : Integrable (F i) := by
    have hm' := (OuterLog.measurable R A (Lp.stronglyMeasurable f).measurable).comp
      (measurable_const (a := y) |>.prodMk measurable_id)
    have hmB : Measurable (B i) := tube_measurable hR _ _
    have hf' : Measurable (F i) := by
      exact (((show Measurable (bracket R y) by unfold bracket; fun_prop).pow_const
        (12:ℕ)).mul hmB).mul (hm'.pow_const (2:ℕ))
    refine hy.mono' hf'.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ B i x := tube_nonneg hR _ _ _
    unfold F weighted_log
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact single_le_sum (f := fun j => B j x) (fun _ _ => tube_nonneg hR _ _ _) hi
  have h i (hi : i ∈ s) := hb hR r _ (ht i hi) _ (ha i hi) y g
    (fun x => H R A f (y,x)) hg (hf i hi)
  have hsum := integrable_finset_sum s fun i hi => (h i hi).1
  refine ⟨hsum, fun x => sum_nonneg fun i _ => by positivity, ?_⟩
  unfold costEnergy row
  rw [integral_finset_sum s (fun i hi => (h i hi).1)]
  refine (sum_le_sum fun i hi => (h i hi).2).trans_eq ?_
  rw [← Finset.mul_sum,← integral_finset_sum s hf]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [weighted_log,tubes,Finset.mul_sum,Finset.sum_mul,F,B]

end
end SedenionicHopf.OuterCorrection
