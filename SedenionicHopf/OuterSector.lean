import SedenionicHopf.OuterAverage
import SedenionicHopf.OuterCorrection
import SedenionicHopf.OuterProjectionExp
import SedenionicHopf.OuterCapWindow

/-!
# Directional testing within a single ordered sector
-/

namespace SedenionicHopf.OuterSector

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterTests OuterTail OuterProjection OuterProjectionSupport OuterProjectionFourier Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The analytic part is uniform in all sector data, including the
exponent p. Only the cap width enters the constants. -/
theorem sector {M : ℝ} (hM : 0 ≤ M) :
    ∃ C J : ℝ, 0 ≤ C ∧ 0 < J ∧ ∀ {R r A p X N U W D : ℝ} {m : ℕ}
      {θ : ℕ → E} {a : ℕ → L²} {f : L²},
      1 ≤ R → 0 < A → 1 ≤ p → p ≤ 2 → Bound volume (power p A f) X →
      (∀ i ∈ range (2^m), ‖θ i‖ = 1) →
      (∀ i ∈ range (2^m), ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      Ordered m θ → 0 ≤ N → Overlap m a N →
      (∑ i ∈ range (2^m), ∫ x, ‖a i x‖^2) ≤ U →
      Bound volume (fun x => OuterCorrection.tubes (range (2^m)) R a θ x ^ 2) W →
      (∑ i ∈ range (2^m), tail R r M f (a i) (θ i)) ≤ D →
      ‖∫ x, f x * conj (total m a x)‖ ≤
        OuterClipped.estimate m A C X N U +
          2 * (Real.sqrt D * Real.sqrt (OuterCorrection.bound J W X)) := by
  obtain ⟨χ,hn,hs⟩ := OuterCapWindow.window
  obtain ⟨C,hC,h44⟩ := OuterClip.decay_bound χ 22
  obtain ⟨L,_,h12⟩ := OuterClip.decay_bound χ 6
  have hm := χ.continuous.measurable
  have hi := (χ.memLp 2 volume).integrable_sq
  obtain ⟨J,hJ,hcorr⟩ := OuterCorrection.corr34 hM hm h12
  refine ⟨C,J,hC,hJ,?_⟩
  intro R r A p X N U W D m θ a f hR hA hp hp' hx hθ ha ho hN he hu hw hd
  have hr := zero_lt_one.trans_le hR
  have hf := (Lp.stronglyMeasurable f).measurable
  obtain ⟨hclip,hc⟩ := OuterClipped.clipped34 hr hA hp hp' hf hx hC hm h44 hN he hu
  obtain ⟨Z,hZ,hz⟩ := hcorr hR hA hp hx hθ ha hw
  obtain ⟨Y,hY,hy⟩ := OuterAverage.tests hr hi hn r M _ a θ f hd
  refine OuterAverage.remove hr hm hi hn m a f (OuterBudget.add hclip
    (scale (by norm_num : (0:ℝ) ≤ 2) (OuterBudget.pair hY hZ))) ?_
  filter_upwards [hc,hz,hy] with y hcy hzy hyy
  intro ht
  have hne (i) (hi : i ∈ range (2^m)) : θ i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hθ i hi]; exact one_ne_zero)
  obtain ⟨g,hg,hre,hsq⟩ := projections hr hA hp hf hx.1 hne ho y
  let w (i : ℕ) := project (θ i) g
  have hpw : ∀ᵐ x, ∀ i ∈ range (2^m), 0 ≤ (w i x).re := by
    filter_upwards [hre] with x h i hi'
    rw [show (w i x).re = _ from h i hi']
    exact div_nonneg (OuterHeight.nonneg _ _) (by norm_num)
  refine OuterPair.estimate ht (hcy w hre hsq) hpw ?_ hyy (hzy g hg)
  intro i hi'
  have hpw' := hpw.mono fun x h => h i hi'
  obtain ⟨d,hd',hdx⟩ := OuterProjectionExp.exists_exp (supported_project (θ i) g) hpw'
  exact OuterProduct.shifted
    (fun x => SchwartzMap.norm_le_seminorm ℝ χ (scaled R y x))
    (hs hr y (θ i) (hθ i hi')) (ha i hi') hpw' hdx hd'

end
end SedenionicHopf.OuterSector
