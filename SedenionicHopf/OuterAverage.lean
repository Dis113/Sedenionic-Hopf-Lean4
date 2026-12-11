import SedenionicHopf.OuterPair

/-!
# Removing the normalized window after directional restriction
-/

namespace SedenionicHopf.OuterAverage

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterTests OuterPair OuterTail
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {R D : ℝ} {χ : E → ℝ}

theorem tests (hR : 0 < R) (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (r M : ℝ) (s : Finset ℕ) (a : ℕ → L²) (θ : ℕ → E) (f : L²)
    (hd : (∑ i ∈ s, tail R r M f (a i) (θ i)) ≤ D) :
    ∃ Z : E → ℝ, Bound (gamma R) Z D ∧ ∀ᵐ y ∂gamma R,
      Bound volume (testEnergy s (fun x => χ (scaled R y x))
        (fun i => OuterTail.restrict R r M f (a i) (θ i))) (Z y) := by
  let u i := OuterTail.restrict R r M f (a i) (θ i)
  have h : Bound volume (fun x => ∑ i ∈ s, ‖u i x‖^2) D := by
    have hj (i) (_ : i ∈ s) : Integrable (fun x => ‖u i x‖^2) :=
      (Lp.memLp _).norm.integrable_sq
    refine ⟨integrable_finset_sum s hj, fun _ => sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    rw [integral_finset_sum s hj]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => integral_restrict R r M f (a i) (θ i))) hd
  have hw := window hR hi hn h
  refine ⟨_,average hw,?_⟩
  filter_upwards [hw.1.prod_right_ae] with y hy
  exact ⟨hy,fun x => hw.2.1 (y,x),le_rfl⟩

/-- Fubini for the original pairing is sufficient. No joint choice of
measurable representatives of the directional projections is required. -/
theorem remove (hR : 0 < R) (hm : Measurable χ) (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (m : ℕ) (a : ℕ → L²) (f : L²)
    {Z : E → ℝ} (hz : Bound (gamma R) Z D)
    (hle : ∀ᵐ y ∂gamma R, Integrable (term (fun x => χ (scaled R y x)) f (total m a)) →
      ‖∫ x, term (fun z => χ (scaled R y z)) f (total m a) x‖ ≤ Z y) :
    ‖∫ x, f x * conj (total m a x)‖ ≤ D := by
  let G (t : E × E) := term (fun z => χ (scaled R t.1 z)) f (total m a) t.2
  have hg : Integrable G (plane R) := by
    have j := (Lp.memLp f).norm.integrable_mul (total_mem m a).norm
    have ha : Measurable (total m a) :=
      Finset.measurable_sum _ fun i _ => (Lp.stronglyMeasurable (a i)).measurable
    have hf := (Lp.stronglyMeasurable f).measurable
    have hm' : Measurable G := by
      have hc : Measurable (fun x => conj (total m a x)) :=
        Complex.continuous_conj.measurable.comp ha
      have hs : Measurable (fun t : E × E => χ (scaled R t.1 t.2)) := by
        unfold scaled
        fun_prop
      exact (hs.pow_const (2:ℕ)).smul ((hf.mul hc).comp measurable_snd)
    refine (OuterWindow.product hR hi j).1.mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    unfold G
    rw [term,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      norm_mul,RCLike.norm_conj,Pi.mul_apply]
  have he : (∫ t, G t ∂plane R) = ∫ x, f x * conj (total m a x) := by
    rw [plane,integral_prod_symm _ hg]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [G,term]
    rw [integral_smul_const,normalize hR (fun z => χ z ^ 2),hn,one_smul]
  rw [← he,plane,integral_prod _ hg]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hg.integral_prod_left.norm hz.1 ?_).trans hz.2.2)
  filter_upwards [hle,hg.prod_right_ae] with y hy hi using hy hi

end
end SedenionicHopf.OuterAverage
