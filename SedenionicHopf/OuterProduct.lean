import SedenionicHopf.OuterTail

/-!
# Two window factors and support of the correction
-/

namespace SedenionicHopf.OuterProduct

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterProjectionSupport OuterProjectionFourier Packet OuterTail
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {R r M : ℝ} {a w d : L²} {θ : E}

/-- Multiplication by a bounded band-limited factor. -/
private theorem product {u v : L²} {s t K : ℝ} (hu : Supported θ s u)
    (hv : Supported θ t v) (hb : ∀ᵐ x, ‖u x‖ ≤ K) :
    ∃ b : L², Supported θ (s+t) b ∧ ∀ᵐ x, b x = u x * v x := by
  have h : MemLp (fun x => u x * v x) 2 := by
    apply (Lp.memLp v).of_le_mul (c := K)
      ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))
    filter_upwards [hb] with x hx
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨h.toLp _,hu.mul hv h.coeFn_toLp,h.coeFn_toLp⟩

def correction (φ : E → ℝ) (a w : L²) (x : E) : ℂ :=
  (φ x ^ 2 : ℝ) • (a x * (Complex.exp (-2 * w x) - 1))

theorem small (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp (-2 * z) - 1‖ ≤ 2 * ‖z‖ := by
  simpa only [mul_zero,Complex.exp_zero,sub_zero] using contract hz (w := 0) le_rfl

theorem bounded (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp (-2 * z) - 1‖ ≤ 2 := by
  have h : ‖Complex.exp (-2 * z)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [hz]
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- Both window factors can be attached to the correction before taking
the inner product. Each lowers its spectral threshold by at most 1/R. -/
theorem shifted {φ : E → ℝ} {K : ℝ} (hk : ∀ x, ‖φ x‖ ≤ K)
    (hφ : ∃ u : L², (∀ᵐ x, u x = (φ x : ℂ)) ∧ Supported θ (-(1/R)) u)
    (ha : ∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r M θ)
    (hw : ∀ᵐ x, 0 ≤ (w x).re)
    (he : ∀ᵐ x, d x = Complex.exp (-2 * w x) - 1) (hd : Supported θ 0 d) :
    ∃ b : L², (∀ᵐ x, b x = correction φ a w x) ∧ Supported θ (r - (M+2)/R) b ∧
      (a = 0 → b = 0) := by
  have hs : Supported θ (r-M/R) a := by
    filter_upwards [ha] with ξ hξ ht
    by_contra hn
    linarith only [(abs_le.mp (hξ hn).1).1,ht]
  have hd' : ∀ᵐ x, ‖d x‖ ≤ 2 := by
    filter_upwards [hw,he] with x hx he'
    rw [he']
    exact bounded _ hx
  obtain ⟨u,hu,hsu⟩ := hφ
  have hb : ∀ᵐ x, ‖u x‖ ≤ K := by
    filter_upwards [hu] with x hx
    rw [hx,Complex.norm_real]; exact hk _
  obtain ⟨v,hv,hv'⟩ := product hd hs hd'
  obtain ⟨c,hc,hc'⟩ := product hsu hv hb
  obtain ⟨b,hb',hb''⟩ := product hsu hc hb
  have hf : ∀ᵐ x, b x = correction φ a w x := by
    filter_upwards [hu,hv',hc',hb'',he] with x h1 h2 h3 h4 h5
    rw [h4,h3,h2,h1,h5,correction,Complex.real_smul,Complex.ofReal_pow]
    ring
  refine ⟨b,hf,?_,?_⟩
  · convert hb' using 1
    ring
  · intro h
    apply Lp.ext
    filter_upwards [hf,Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hz
    simp only [hx,correction,h,hz,Pi.zero_apply,zero_mul,smul_zero]

end
end SedenionicHopf.OuterProduct
