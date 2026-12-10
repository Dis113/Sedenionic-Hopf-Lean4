import SedenionicHopf.ShellSplit

/-!
# The literal radial shell mass of Lemma 20.10

The orthogonal quarter-turn preserves length. After scaling by λ⁻¹
and then R⁻¹, the radial argument is exactly √s/R. The positive part
is taken before multiplication by the deconvolution weight.
-/

namespace SedenionicHopf.ShellRadial

open MeasureTheory EuclideanWirtinger BargmannInput BargmannLinearization
  FourierPositive GaussianCorrelationConsequences
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {a : SchwartzMap (Source n) ℂ}

/-- The normalized weighted integral over the closed shell. -/
def mass (r : ℝ → ℝ) (T S R : ℝ) (G : Source n → Source d) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  ((S ^ 2 / 2) ^ n)⁻¹ * ∫ ξ in U,
    max (r (Real.sqrt (s ξ) / R)) 0 * Real.exp (π * lam * s ξ) * ‖b ξ‖ ^ 2

theorem argument {lam R : ℝ} (hl : 0 < lam) (hR : 0 < R) (ξ : Source n) :
    ‖R⁻¹ • -((1 / lam) • (ComplexStructure.canonical n).J ξ)‖ =
      Real.sqrt (‖ξ‖ ^ 2 / lam ^ 2) / R := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← ShellSplit.norm_sq_rotated hl,
    Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul _ R]

/-- Identification with the function on the rotated frequency space. -/
theorem eq_mass (r : ℝ → ℝ) (ha : ∀ x, (a x).re = r ‖x‖)
    (T S : ℝ) {R : ℝ} (hR : 0 < R) (G : Source n → Source d) :
    ShellSplit.shell a T S R G = mass r T S R G := by
  have hl : 0 < 1 + (S ^ 2)⁻¹ := by positivity
  unfold ShellSplit.shell mass
  simp only [ha, argument hl hR]

/-- Even on the full frequency space the positive-part integrand is
integrable for the deconvolved transform of a controlled lift. -/
theorem integrable (r : ℝ → ℝ) (ha : ∀ x, (a x).re = r ‖x‖)
    (hp : HasNonnegativeFourier a) {T S R ε : ℝ} {G : Source n → Source d}
    (hT : 0 < T) (hR : 0 < R) (hg : Good T ε G) (hε : ε ≤ 1) :
    let lam := 1 + (S ^ 2)⁻¹
    let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
    let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
    Integrable (fun ξ => max (r (Real.sqrt (s ξ) / R)) 0 *
      Real.exp (π * lam * s ξ) * ‖b ξ‖ ^ 2) := by
  intro lam s b
  let z (ξ : Source n) := -((1 / lam) • (ComplexStructure.canonical n).J ξ)
  let u (ξ : Source n) := max (a (R⁻¹ • z ξ)).re 0
  let w (ξ : Source n) := ‖deconvolved lam (field T G) ξ‖ ^ 2
  have hl : 0 < lam := by unfold lam; positivity
  have hi : Integrable w :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
      (ComplexStructure.canonical n) hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε) hT.le
  have hu : Continuous u := by
    have hj := (ComplexStructure.canonical n).J.continuous
    have hc := a.continuous
    unfold u z
    fun_prop
  have hb (ξ : Source n) : ‖u ξ‖ ≤ (a 0).re := by
    unfold u
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (abs_le.mp (abs_re_le_origin hp _)).2 (origin_nonneg hp)
  refine (hi.bdd_mul hu.aestronglyMeasurable ⟨_, hb⟩).congr (Filter.Eventually.of_forall ?_)
  intro ξ
  have he : w ξ = Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2 :=
    ShellSplit.norm_sq_deconvolved _ _ _ _
  have he' : π * lam * s ξ = π * ‖ξ‖ ^ 2 / lam := by unfold s; field_simp; ring
  dsimp only [u, z]
  rw [he, ha, argument hl hR, he', mul_assoc]

end
end SedenionicHopf.ShellRadial
