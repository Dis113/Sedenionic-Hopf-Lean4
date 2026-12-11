import SedenionicHopf.Chapter20DualKernel
import SedenionicHopf.DualPair
import SedenionicHopf.DualReconstruction
import SedenionicHopf.DualCorrelation

/-!
# The uniform inverse Fourier estimate dual33 in Theorem 20.13

We reconstruct the inverse transform from the actual correlation and the
shifted shell kernels. The two weighted estimates are balanced at scale R
by the elementary inequality 2ab ≤ a² + b².
-/

namespace SedenionicHopf.Chapter20Dual

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  WindowDecay Chapter20DualKernel
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {R S T ε : ℝ} {G : Source n → Source d}

/-- Thin-shell localization of the deconvolved trace. -/
def localized (T S R : ℝ) (G : Source n → Source d) (ξ : Source n) : ℂ :=
  let lam := 1 + (S ^ 2)⁻¹
  (DualSymbol.cutoff R lam ξ : ℂ) * deconvolved lam (field T G) ξ

theorem lambda_bounds (hS : 1 ≤ S) : 1 ≤ 1 + (S ^ 2)⁻¹ ∧ 1 + (S ^ 2)⁻¹ ≤ 2 := by
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hS (n := 2))]⟩

theorem regular (hr : 1 ≤ R) (hS : 1 ≤ S) (hg : Good T ε G) (hε : ε ≤ 1) :
    Continuous (localized T S R G) ∧ HasCompactSupport (localized T S R G) := by
  let lam := 1 + (S ^ 2)⁻¹
  have hl : 0 < lam := by unfold lam; positivity
  have hi : Integrable (density lam (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl
      (G := fun w j => G w j) (BargmannInput.integrable hg hε)
  have hd : Continuous (deconvolved lam (field T G)) := by
    unfold deconvolved
    exact Continuous.mul (by fun_prop) (FourierPositive.continuous_transform hi.ofReal)
  obtain ⟨hl₁,hl₂⟩ := lambda_bounds hS
  exact ⟨(Complex.continuous_ofReal.comp (DualSymbol.smooth n R lam).continuous).mul hd,
    ((DualSymbol.compact n hr hl₁ hl₂).comp_left
      (g := Complex.ofReal) Complex.ofReal_zero).mul_right⟩

private theorem balance [NeZero n] (hr : 0 < R) {A D t : ℝ}
    (h : 2 * R * t ≤ A * R ^ (2*n) + R ^ 2 * (D * R ^ (2*n-2))) :
    t ≤ (A + D) * R ^ (2*n-1) / 2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) hr)
  refine h.trans_eq ?_
  have h₁ : R * R ^ (2*n-1) = R ^ (2*n) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h₂ : R ^ 2 * R ^ (2*n-2) = R ^ (2*n) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  linear_combination D * h₂ - (A + D) * h₁

/-- Equation dual33 for the actual inverse Fourier integral, uniformly at
every spatial point, in every target dimension and for all large Q. -/
theorem dual33 (n : ℕ) [NeZero n] {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ z, ‖𝓕⁻ (localized (Q ^ 2) (width κ Q) R G) z‖ ≤ K * R ^ (2*n-1) := by
  let m := 2*n+1
  obtain ⟨A,hA,ha⟩ := Chapter20WeightedCorrelation.weighted n
    (Nat.lt_succ_self (2*n)) hB hκ hμ C p
  obtain ⟨D,hD,hd⟩ := Chapter20DualKernel.weighted n m
  refine ⟨1 + 2 ^ n * ((A + D) / 2), by positivity, ?_⟩
  filter_upwards [ha, width_large hκ, eventually_gt_atTop (0 : ℝ),
    ExponentialAbsorption.eventually_pow_mul_exp_le C p hB] with Q hu hS hQ hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R hg z
  let lam := 1 + (width κ Q ^ 2)⁻¹
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by nlinarith)
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨hl₁,hl₂⟩ := lambda_bounds hS
  have hl : 0 < lam := zero_lt_one.trans_le hl₁
  let K := correlation (ComplexStructure.canonical n) lam (field (Q ^ 2) G)
  let L := kernel (n := n) R lam
  obtain ⟨hi,hc⟩ := DualCorrelation.regular hl hg hε
  obtain ⟨hs,ht,hb⟩ := hd hr hl₁ hl₂
  have hh := DualPair.bound (m := m) hr' z K L hi hc (hu hg z) hs ht hb
  have he := balance (n := n) (A := A) (D := D) hr' hh
  have hre : 𝓕⁻ (localized (Q ^ 2) (width κ Q) R G) z =
      (lam ^ n) • ∫ h, ∫ x, K h x * L h (z - x) :=
    DualReconstruction.reconstruct hl hg hε (DualSymbol.smooth n R lam).continuous
      (DualSymbol.compact n hr hl₁ hl₂) z
  rw [hre, norm_smul, Real.norm_of_nonneg (pow_nonneg hl.le n)]
  refine (mul_le_mul (pow_le_pow_left₀ hl.le hl₂ n) he (norm_nonneg _) (by positivity)).trans ?_
  rw [add_mul (1 : ℝ), one_mul]
  exact (show (2 : ℝ) ^ n * ((A + D) * R ^ (2*n-1) / 2) =
    2 ^ n * ((A + D) / 2) * R ^ (2*n-1) by ring).trans_le
    (le_add_of_nonneg_left (by positivity))

end
end SedenionicHopf.Chapter20Dual
