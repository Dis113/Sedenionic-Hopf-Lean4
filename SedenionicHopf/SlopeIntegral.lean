import SedenionicHopf.ShellRadial

/-!
# The Fourier energy on the expanded annulus of Theorem 20.11

A pointwise slope estimate on the closed shell controls the actual
mass from Lemma 20.10 by the fourth-power weighted Fourier integral.
This step uses no commutator estimate for the spatial window.
-/

namespace SedenionicHopf.SlopeIntegral

open MeasureTheory EuclideanWirtinger BargmannInput BargmannLinearization
  FourierPositive GaussianCorrelationConsequences
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {a : SchwartzMap (Source n) ℂ}

/-- The square of the weighted Fourier norm divided by the window volume. -/
def energy (T S R : ℝ) (G : Source n → Source d) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let A := {ξ : Source n | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  ((S ^ 2 / 2) ^ n)⁻¹ * ∫ ξ in A, ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2

theorem energy_nonneg (T S R : ℝ) (G : Source n → Source d) : 0 ≤ energy T S R G := by
  unfold energy
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- The weight is bounded on the expanded annulus, where the energy
integrand is dominated by a constant times the deconvolved density. -/
theorem integrable_energy {T S R ε : ℝ} {G : Source n → Source d}
    (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) :
    let lam := 1 + (S ^ 2)⁻¹
    let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
    let A := {ξ : Source n | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}
    let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
    IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2) A := by
  intro lam s A b
  have hl : 0 < lam := by unfold lam; positivity
  have hm : Measurable s := by unfold s; fun_prop
  have hA : MeasurableSet A := (measurableSet_le measurable_const hm).inter
    (measurableSet_le hm measurable_const)
  have hi : Integrable (fun ξ => ‖deconvolved lam (field T G) ξ‖ ^ 2) :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
      (ComplexStructure.canonical n) hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε) hT.le
  have hb : Continuous b := by
    have hh : Integrable (traceDensity T S G) :=
      Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n)
        hl (G := fun w j => G w j) (BargmannInput.integrable hg hε)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hh.ofReal
  have hc : Continuous (fun ξ => ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2) := by fun_prop
  refine (hi.const_mul ((2 * R ^ 2 * lam ^ 2) ^ 2)).integrableOn.mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hA] with ξ hξ
  have hξ' : ‖ξ‖ ^ 2 ≤ 2 * R ^ 2 * lam ^ 2 := (div_le_iff₀ (sq_pos_of_pos hl)).mp hξ.2
  have hpow : ‖ξ‖ ^ 4 ≤ (2 * R ^ 2 * lam ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hξ' _
  have he : ‖deconvolved lam (field T G) ξ‖ ^ 2 =
      Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2 := ShellSplit.norm_sq_deconvolved _ _ _ _
  rw [Real.norm_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2 by positivity), he]
  exact mul_le_mul hpow (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr
    (by positivity))) (sq_nonneg _) (sq_nonneg _)

/-- Apply the scalar multiplier bound only on the original shell. -/
theorem mass_le (r : ℝ → ℝ) (ha : ∀ x, (a x).re = r ‖x‖) (hp : HasNonnegativeFourier a)
    {T S R ε C : ℝ} {G : Source n → Source d}
    (hT : 0 < T) (hR : 0 < R) (hg : Good T ε G) (hε : ε ≤ 1)
    (hC : 0 ≤ C) (hm : ∀ s : ℝ, R ^ 2 / 2 ≤ s → s ≤ R ^ 2 →
      max (r (Real.sqrt s / R)) 0 * Real.exp (π * (1 + (S ^ 2)⁻¹) * s) ≤
        C * ((1 + (S ^ 2)⁻¹) ^ 4 * s ^ 2)) :
    ShellRadial.mass r T S R G ≤ C * energy T S R G := by
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let A := {ξ : Source n | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  let w (ξ : Source n) := ‖ξ‖ ^ 4 * ‖b ξ‖ ^ 2
  let V := (S ^ 2 / 2) ^ n
  have hv : 0 ≤ V⁻¹ := by unfold V; positivity
  have hl : 0 < lam := by unfold lam; positivity
  have hs : Measurable s := by unfold s; fun_prop
  have hu : MeasurableSet U := (measurableSet_le measurable_const hs).inter
    (measurableSet_le hs measurable_const)
  have hsub : U ⊆ A := by
    intro ξ hξ
    exact ⟨(by linarith [sq_nonneg R] : R ^ 2 / 3 ≤ R ^ 2 / 2).trans hξ.1,
      hξ.2.trans (by linarith [sq_nonneg R])⟩
  have hi : IntegrableOn w A := integrable_energy hT hg hε
  have hle : (∫ ξ in U, w ξ) ≤ ∫ ξ in A, w ξ :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun ξ => by
      unfold w; positivity) (Filter.Eventually.of_forall hsub)
  have hpos := ShellRadial.integrable r ha hp (S := S) hT hR hg hε
  unfold ShellRadial.mass energy
  dsimp only
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ hv
  apply le_trans _ (mul_le_mul_of_nonneg_left hle hC)
  rw [← integral_const_mul]
  apply setIntegral_mono_on hpos.integrableOn ((hi.mono_set hsub).const_mul C) hu
  intro ξ hξ
  have he : lam ^ 4 * s ξ ^ 2 = ‖ξ‖ ^ 4 := by
    unfold s
    field_simp
    ring
  have hh : max (r (Real.sqrt (s ξ) / R)) 0 * Real.exp (π * lam * s ξ) ≤
      C * (lam ^ 4 * s ξ ^ 2) := hm _ hξ.1 hξ.2
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (‖b ξ‖))).trans_eq (mul_assoc _ _ _)

end
end SedenionicHopf.SlopeIntegral
