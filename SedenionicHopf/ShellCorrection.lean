import SedenionicHopf.ShellSplit
import SedenionicHopf.ShellMatrixFubini
import SedenionicHopf.GaussianCorrectionMass

/-!
# Removing the corrected test after the Gaussian correlation identity

Take real parts after convolution. This argument works for a complex
Schwartz test and uses no unproved reality assertion about the inverse
Fourier transform of the corrected multiplier.
-/

namespace SedenionicHopf.ShellCorrection

open MeasureTheory FourierScaling FourierPositive GaussianCorrection
  GaussianCorrectionMass EuclideanWirtinger GaussianCorrelationConsequences
  BargmannInput
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d k : ℕ} {G : Source n → Source d} {a : SchwartzMap (Source n) ℂ}
  {Q T S R ε κ μ : ℝ}

private theorem compare {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w : X → ℝ} {f g : X → ℂ} {L V : ℝ} (hV : 0 < V)
    (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => (g x).re * w x) ν)
    (hf : Integrable (fun x => (f x).re * w x) ν)
    (he : Integrable (fun x => ‖g x - (L : ℂ) * f x‖ * w x / V) ν) :
    V⁻¹ * (∫ x, (g x).re * w x ∂ν) ≤ L * V⁻¹ * (∫ x, (f x).re * w x ∂ν) +
      ∫ x, ‖g x - (L : ℂ) * f x‖ * w x / V ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul _) he]
  refine integral_mono (hi.const_mul _) ((hf.const_mul _).add he) (fun x => ?_)
  have h := Complex.re_le_norm (g x - (L : ℂ) * f x)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (hw x) (inv_nonneg.mpr hV.le))
  simp only [div_eq_mul_inv]
  linarith only [h']

/-- The explicit error of the convolution for the actual Bargmann lift. -/
theorem remove (ha : HasNonnegativeFourier a)
    (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1)
    (hS : 1 ≤ S) (hs : S ^ 2 = κ ^ 2 * Q ^ 3) (hQ : 1 ≤ Q)
    (hμ : 0 < μ) (hR : 0 < R) (hr : μ * Q ≤ R ^ 2) (hk : 3 * n + 1 ≤ k) :
    let cs := ComplexStructure.canonical n
    let lam := 1 + (S ^ 2)⁻¹
    let V := (S ^ 2 / 2) ^ n
    let D := deconvolved lam (field T G)
    let φ := corrected (dilate a R hR) lam k
    V⁻¹ * (∫ ξ, (∫ h, φ h *
      (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)).re * ‖D ξ‖ ^ 2) ≤
      (lam ^ n)⁻¹ * V⁻¹ * (∫ ξ, (dilate a R hR (-((1 / lam) • cs.J ξ))).re * ‖D ξ‖ ^ 2) +
        coefficient a n k κ μ / Q ^ 2 := by
  intro cs lam V D φ
  have hl : 0 < lam := by unfold lam; positivity
  have hp := zero_lt_one.trans_le hS
  have hV : 0 < V := by unfold V; positivity
  have hD : Integrable (fun ξ => ‖D ξ‖ ^ 2) :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved cs hl
      (G := fun w j => G w j) (BargmannInput.integrable hg hε) hT.le
  have hf := ShellSplit.integrable_test ha hR lam hD
  have hi := ShellMatrixFubini.integrable_rhs cs hl hD φ
  have he := (weighted_bargmann a hT hg hε hS hs (zero_lt_one.trans_le hQ)
    hμ hR hr (k := k) (by omega)).1
  have hb := weighted_bargmann_quadratic a hT hg hε hS hs hQ hμ hR hr hk
  have hm := compare (f := fun ξ => dilate a R hR (-((1 / lam) • cs.J ξ)))
    (L := (lam ^ n)⁻¹) hV (fun ξ => sq_nonneg ‖D ξ‖) hi hf
    (g := fun ξ => ∫ h, φ h * (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)) he
  exact hm.trans (add_le_add le_rfl hb)

end
end SedenionicHopf.ShellCorrection
