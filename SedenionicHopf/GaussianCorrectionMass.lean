import SedenionicHopf.GaussianCorrectionConvolution
import SedenionicHopf.BargmannInput

/-!
# Spectrally weighted error in Lemma 20.10

The exact power of λ gained in the Taylor remainder cancels the factor
λ^(3n) from Corollary 20.9a once k+1 ≥ 2n. With S² = κ²Q³ and R² ≥ μQ
this gives an explicit bound of order Q^(3n-k-1) for the absolute error,
uniform in the dimension of the target and in the admissible input.
-/

namespace SedenionicHopf.GaussianCorrectionMass

open MeasureTheory FourierScaling GaussianCorrection GaussianCorrectionConvolution
  EuclideanWirtinger GaussianCorrelationConsequences
open scoped Real

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n k : ℕ} {lam R W : ℝ}

/-- Error in the shifted Gaussian test at the frequency ξ. -/
def discrepancy (cs : ComplexStructure V) (n : ℕ) (a : SchwartzMap V ℂ)
    (lam R : ℝ) (hR : 0 < R) (k : ℕ) (ξ : V) : ℂ :=
  (∫ h, corrected (dilate a R hR) lam k h *
    (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)) -
      (((lam ^ n)⁻¹ : ℝ) : ℂ) * dilate a R hR (-((1 / lam) • cs.J ξ))

theorem measurable_discrepancy (cs : ComplexStructure V) (n : ℕ) (a : SchwartzMap V ℂ)
    (lam R : ℝ) (hR : 0 < R) (k : ℕ) :
    StronglyMeasurable (discrepancy cs n a lam R hR k) := by
  unfold discrepancy
  apply StronglyMeasurable.sub
  · apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry
    have hj := cs.J.continuous
    have hf := (corrected (dilate a R hR) lam k).continuous
    fun_prop
  · apply Continuous.stronglyMeasurable
    have hj := cs.J.continuous
    have hf := (dilate a R hR).continuous
    fun_prop

theorem discrepancy_le (cs : ComplexStructure V) (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 0 < lam) (hR : 0 < R) (k : ℕ) (ξ : V) :
    ‖discrepancy cs n a lam R hR k ξ‖ ≤
      (lam ^ (n + (k+1)))⁻¹ * (errorConstant a k * (R ^ (2*k+2))⁻¹) := by
  let t := (1 / lam) • cs.J ξ
  have he := uniform_sharp hdim a hlam hR k (-t)
  rw [← integral_sub_left_eq_self _ volume (-t)] at he
  simp only [sub_sub_cancel] at he
  simpa only [show ∀ h : V, -t - h = -(h + t) from fun h => by abel,
    norm_neg] using he

/-- Weighted absolute error for any square-integrable spectral amplitude. -/
theorem weighted (cs : ComplexStructure V) (hdim : Module.finrank ℝ V = 2 * n)
    (a : SchwartzMap V ℂ) (hlam : 0 < lam) (hR : 0 < R) (k : ℕ)
    (hW : 0 < W) {D : V → ℂ} (hD : Integrable (fun ξ => ‖D ξ‖ ^ 2)) :
    Integrable (fun ξ => ‖discrepancy cs n a lam R hR k ξ‖ * ‖D ξ‖ ^ 2 / W) ∧
      (∫ ξ, ‖discrepancy cs n a lam R hR k ξ‖ * ‖D ξ‖ ^ 2 / W) ≤
        (lam ^ (n + (k+1)))⁻¹ * (errorConstant a k * (R ^ (2*k+2))⁻¹) *
          (∫ ξ, ‖D ξ‖ ^ 2) / W := by
  have hb := discrepancy_le cs hdim a hlam hR k
  have hf := (hD.bdd_mul (measurable_discrepancy cs n a lam R hR k).norm.aestronglyMeasurable
    ⟨_, fun ξ => by simpa only [norm_norm] using hb ξ⟩).div_const W
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul, ← integral_div]
  exact integral_mono hf ((hD.const_mul _).div_const W)
    (fun ξ => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb ξ) (sq_nonneg _)) hW.le)

variable {Q S κ μ : ℝ}

/-- Constant in the normalized error bound when the weighted lift has
norm at most 2. In particular it is independent of Q and of the lift. -/
def coefficient (a : SchwartzMap V ℂ) (n k : ℕ) (κ μ : ℝ) : ℝ :=
  errorConstant a k * 4 ^ n * 2 ^ 4 * (κ ^ 2 / 2) ^ n / μ ^ (k+1)

theorem coefficient_nonneg (a : SchwartzMap V ℂ) (n k : ℕ) (κ : ℝ) (hμ : 0 < μ) :
    0 ≤ coefficient a n k κ μ := by
  have hc := errorConstant_nonneg a k
  unfold coefficient
  positivity

private theorem scale (a : SchwartzMap V ℂ) (hlam : 1 ≤ lam)
    (hQ : 0 < Q) (hμ : 0 < μ) (hr0 : 0 < R) (hr : μ * Q ≤ R ^ 2)
    (hW : 0 < W) (hw : W = (κ ^ 2 * Q ^ 3 / 2) ^ n)
    (hk : 2 * n ≤ k+1) {m : ℝ} (hm : m ≤ (4 * lam ^ 3) ^ n * 2 ^ 4 * W ^ 2) :
    (lam ^ (n + (k+1)))⁻¹ * (errorConstant a k * (R ^ (2*k+2))⁻¹) * m / W ≤
      coefficient a n k κ μ * (Q ^ (3*n) / Q ^ (k+1)) := by
  have hc := errorConstant_nonneg a k
  have hl := zero_lt_one.trans_le hlam
  have hpow : (lam ^ (n + (k+1)))⁻¹ * (lam ^ 3) ^ n ≤ 1 := by
    rw [← pow_mul, inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hlam (by omega)
  have hR : (R ^ (2*k+2))⁻¹ ≤ ((μ * Q) ^ (k+1))⁻¹ := by
    rw [show 2*k+2 = 2*(k+1) by omega, pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr _)
  calc
    _ ≤ (lam ^ (n + (k+1)))⁻¹ * (errorConstant a k * (R ^ (2*k+2))⁻¹) *
        ((4 * lam ^ 3) ^ n * 2 ^ 4 * W ^ 2) / W :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hW.le
    _ = ((lam ^ (n + (k+1)))⁻¹ * (lam ^ 3) ^ n) *
        (errorConstant a k * 4 ^ n * 2 ^ 4 * W * (R ^ (2*k+2))⁻¹) := by
      rw [mul_pow 4, div_eq_iff hW.ne']
      ring
    _ ≤ 1 * (errorConstant a k * 4 ^ n * 2 ^ 4 * W * ((μ * Q) ^ (k+1))⁻¹) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity) zero_le_one
    _ = _ := by
      rw [hw, coefficient, show κ ^ 2 * Q ^ 3 / 2 = (κ ^ 2 / 2) * Q ^ 3 by ring,
        mul_pow (_ / 2), ← pow_mul, mul_pow μ]
      ring

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {G : Source n → Source d} {T ε : ℝ}

/-- Integrated convolution error for the actual deconvolved transform of
the local Bargmann lift. The shell radius may have any nonnegative offset
in R² = μQ + t. -/
theorem weighted_bargmann (a : SchwartzMap (Source n) ℂ)
    (hT : 0 < T) (hg : BargmannInput.Good T ε G) (hε : ε ≤ 1)
    (hS : 1 ≤ S) (hs : S ^ 2 = κ ^ 2 * Q ^ 3) (hQ : 0 < Q)
    (hμ : 0 < μ) (hR : 0 < R) (hr : μ * Q ≤ R ^ 2) (hk : 2 * n ≤ k+1) :
    let lam := 1 + (S ^ 2)⁻¹
    let W := (S ^ 2 / 2) ^ n
    let D := deconvolved lam (BargmannInput.field T G)
    let E := discrepancy (ComplexStructure.canonical n) n a lam R hR k
    Integrable (fun ξ => ‖E ξ‖ * ‖D ξ‖ ^ 2 / W) ∧
      (∫ ξ, ‖E ξ‖ * ‖D ξ‖ ^ 2 / W) ≤
        coefficient a n k κ μ * (Q ^ (3*n) / Q ^ (k+1)) := by
  intro lam W D E
  have hs0 := zero_lt_one.trans_le hS
  have hW : 0 < W := by unfold W; positivity
  have hlam : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  have hl := zero_lt_one.trans_le hlam
  have hD : Integrable (fun ξ => ‖D ξ‖ ^ 2) :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
      (ComplexStructure.canonical n) hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε) hT.le
  have hm := BargmannInput.spectral_bound hT hg hε hS
  obtain ⟨hi,hb⟩ := weighted (ComplexStructure.canonical n) (BargmannInput.dim n) a hl hR k hW hD
  exact ⟨hi, hb.trans (scale a hlam hQ hμ hR hr hW (by unfold W; rw [hs]) hk hm)⟩

/-- For this error term alone, truncation at k = 3n + 1 already
suffices for inverse quadratic decay. -/
theorem weighted_bargmann_quadratic (a : SchwartzMap (Source n) ℂ)
    (hT : 0 < T) (hg : BargmannInput.Good T ε G) (hε : ε ≤ 1)
    (hS : 1 ≤ S) (hs : S ^ 2 = κ ^ 2 * Q ^ 3) (hQ : 1 ≤ Q)
    (hμ : 0 < μ) (hR : 0 < R) (hr : μ * Q ≤ R ^ 2) (hk : 3 * n + 1 ≤ k) :
    let lam := 1 + (S ^ 2)⁻¹
    let W := (S ^ 2 / 2) ^ n
    let D := deconvolved lam (BargmannInput.field T G)
    let E := discrepancy (ComplexStructure.canonical n) n a lam R hR k
    (∫ ξ, ‖E ξ‖ * ‖D ξ‖ ^ 2 / W) ≤ coefficient a n k κ μ / Q ^ 2 := by
  intro lam W D E
  have hq := zero_lt_one.trans_le hQ
  apply (weighted_bargmann a hT hg hε hS hs hq hμ hR hr (k := k) (by omega)).2.trans
  rw [div_eq_mul_inv (coefficient _ _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg _ _ _ _ hμ)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hQ (by omega)

end
end SedenionicHopf.GaussianCorrectionMass
