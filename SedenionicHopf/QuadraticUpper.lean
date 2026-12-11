import SedenionicHopf.QuadraticDirectional
import SedenionicHopf.QuadraticModeCost
import SedenionicHopf.QuadraticPadding

/-!
# The upper bound in Theorem 20.2

The rescaled theta modes have distinct real frequencies and signs of
absolute value one. Their mean square therefore gives the factor
`√K` in the leading coefficient. No auxiliary Fourier test is used.
-/

namespace SedenionicHopf.QuadraticUpper

open Filter MeasureTheory EuclideanWirtinger PolarizedMultiplier PolarizedSpan
  PolarizedKernel QuadraticPadding
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : ℝ}

def frequency (q : ℕ) (v : Source n) : Source n →L[ℝ] ℝ :=
  (2 * π * (q : ℝ)) • (Complex.imCLM.comp ((innerSL ℂ v).restrictScalars ℝ)).comp
    ((√(q : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Source n))

theorem frequency_apply (q : ℕ) (v x : Source n) :
    frequency q v x = 2 * π * q * (⟪v,(√(q : ℝ))⁻¹ • x⟫_ℂ).im := rfl

theorem frequency_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (frequency (n := n) q) := by
  intro v w h
  have hh (y : Source n) : (⟪v,y⟫_ℂ).im = (⟪w,y⟫_ℂ).im := by
    have he := DFunLike.congr_fun h (√(q : ℝ) • y)
    rw [frequency_apply, frequency_apply, inv_smul_smul₀ (by positivity : √(q : ℝ) ≠ 0)] at he
    exact mul_left_cancel₀ (by positivity : 2 * π * (q : ℝ) ≠ 0) he
  have hz : (⟪v-w, Complex.I • (v-w)⟫_ℂ).im = 0 := by
    rw [inner_sub_left, Complex.sub_im, hh, sub_self]
  rw [inner_smul_right, Complex.mul_im, Complex.I_im, Complex.I_re, zero_mul, one_mul,
    zero_add] at hz
  have hs : ‖v-w‖ ^ 2 = 0 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))

theorem abs_re_chi (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) : |(chi q B r).re| = 1 := by
  have him : (chi q B r).im = 0 := by
    have h := congrArg Complex.im (conj_chi q B r)
    rw [Complex.conj_im] at h
    linarith
  have hr : ((chi q B r).re : ℂ) = chi q B r := by apply Complex.ext <;> simp [him]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hr, norm_chi]

/-- Sharp upper estimate along the dimensions q^n of the theta systems. -/
theorem powers [Nonempty ι] (b : Basis ι ℝ (Source n)) (B : ι → ι → ℤ)
    (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) (hs : ∀ r, r ∈ s ↔ ‖point b r‖ ^ 2 = μ)
    (hcard : 0 < s.card) (hB : ∀ i j, (⟪b j,b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) :
    upperPowers n μ s.card := by
  obtain ⟨C,hC,h⟩ := QuadraticDirectional.estimate b B hμ hmin s hs hB hvol
  refine ⟨QuadraticModeCost.loss n s.card μ C, QuadraticModeCost.loss_nonneg n s.card hμ hC, ?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with q hq hpos
  obtain ⟨f,hf,hd⟩ := hq
  let e := Real.exp (-(π * μ / 2) * (q : ℝ))
  let a := fun r => -π * (q : ℝ) * e * (chi q B r).re
  have hinj : Set.InjOn (fun r => frequency q (point b r)) ↑s := by
    intro i _ j _ hij
    apply (pointEquiv b).injective
    exact Subtype.ext (by simpa only [coe_pointEquiv] using frequency_injective hpos hij)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have ha (i) (_ : i ∈ s) : |a i| = π * (q : ℝ) * e := by
    dsimp only [a]
    rw [abs_mul, abs_re_chi, mul_one, neg_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  exact QuadraticModeCost.bound hf s hcard (point b) (fun i => frequency q (point b i)) a
    hinj hμ (by exact_mod_cast hpos : 1 ≤ (q : ℝ)) he hC (fun i hi => (hs i).mp hi) ha hd

end
end SedenionicHopf.QuadraticUpper
