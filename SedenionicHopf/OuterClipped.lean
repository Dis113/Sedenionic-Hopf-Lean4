import SedenionicHopf.OuterClip

/-!
# Averaged majorant of the damped term (clipped34)
-/

namespace SedenionicHopf.OuterClipped

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterTests OuterClip
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The majorant has no dependence on the choice of representatives
of any projected function as the center varies. -/
def cost (R A p C : ℝ) (f : E → ℂ) (m : ℕ) (a : ℕ → L²) (y : E) : ℝ :=
  C * A * (row (localize R (root p A f m a)) y +
    2 * (Real.sqrt (row (localize R (energy m a)) y) *
      Real.sqrt (m * row (fun t => H R A f t ^ 2) y)))

def estimate (m : ℕ) (A C X N U : ℝ) : ℝ :=
  C * A * (mass * (Real.sqrt X * Real.sqrt (N*U)) +
    2 * (Real.sqrt (mass * ((m+1:ℝ)*N*U)) * Real.sqrt (m * (2*(mass*X)))))

variable {m : ℕ} {R A p C X N U : ℝ} {f : E → ℂ} {a : ℕ → L²} {χ : E → ℝ}

/-- Both the averaged estimate and a bound at almost every center for
*any* choice of the exponents satisfying the two projection estimates. -/
theorem clipped34 (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hf : Measurable f) (hi : Bound volume (power p A f) X)
    (hC : 0 ≤ C) (hm : Measurable χ) (hχ : ∀ z, (1 + ‖z‖)^44 * χ z ^ 2 ≤ C)
    (hN : 0 ≤ N) (ho : Overlap m a N)
    (hu : (∑ i ∈ range (2^m), ∫ x, ‖a i x‖^2) ≤ U) :
    Bound (gamma R) (cost R A p C f m a) (estimate m A C X N U) ∧
    ∀ᵐ y ∂gamma R, ∀ w : ℕ → L²,
      (∀ᵐ x, ∀ i ∈ range (2^m), (w i x).re = H R A f (y,x) / 2) →
      Bound volume (fun x => Ssq m (fun i => w i x)) (m * row (fun t => H R A f t ^ 2) y) →
      Bound volume (fun x => χ (scaled R y x)^2 * ‖f x‖ * ‖damp m a w x‖)
        (cost R A p C f m a y) := by
  obtain ⟨hr,hF⟩ := energies hN ho hu
  have ht := local_bound hR (OuterBudget.pair hi hr)
  have hk := local_bound hR hF
  have hH := OuterBudget.square hR hA hp hf hi
  constructor
  · exact scale (mul_nonneg hC hA.le) (OuterBudget.add (average ht)
      (scale (by norm_num : (0:ℝ) ≤ 2) (OuterBudget.pair (average hk)
        (scale (Nat.cast_nonneg m) (average hH)))))
  filter_upwards [ht.1.prod_right_ae,hk.1.prod_right_ae] with y hy hz
  intro w hw hs
  have h1 : Bound volume (fun x => localize R (root p A f m a) (y,x))
      (row (localize R (root p A f m a)) y) := ⟨hy, fun _ => ht.2.1 _, le_rfl⟩
  have h2 : Bound volume (fun x => localize R (energy m a) (y,x))
      (row (localize R (energy m a)) y) := ⟨hz, fun _ => hk.2.1 _, le_rfl⟩
  have h := scale (mul_nonneg hC hA.le) (OuterBudget.add h1
    (scale (by norm_num : (0:ℝ) ≤ 2) (OuterBudget.pair h2 hs)))
  have hd : Measurable (damp m a w) := by
    apply Finset.measurable_sum
    intro i _
    exact (Lp.stronglyMeasurable (a i)).measurable.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Lp.stronglyMeasurable (w i)).measurable))
  have hχm := hm.comp (show Continuous (scaled R y) by unfold scaled; fun_prop).measurable
  have hle := hw.mono fun x hx => pointwise (a := a) hR hA hp hp' hχ y x hx
  have hj := h.1.mono' (((hχm.pow_const (2:ℕ)).mul hf.norm).mul hd.norm).aestronglyMeasurable
    (hle.mono fun x hx => by rw [Real.norm_of_nonneg (by positivity)]; exact hx)
  exact ⟨hj,fun x => by positivity,(integral_mono_ae hj h.1 hle).trans h.2.2⟩

end
end SedenionicHopf.OuterClipped
