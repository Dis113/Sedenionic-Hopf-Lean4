import SedenionicHopf.PatchDecay
import SedenionicHopf.PatchRows
import SedenionicHopf.PatchIntegral
import SedenionicHopf.ShellScales

/-!
# Equation patch33 of Theorem 20.13

The constants are uniform in the target dimension and both centers.
The parameter H permits all positive radii with R² ≤ H Q, including
R² = μ Q + 1 for large Q.
-/

namespace SedenionicHopf.Chapter20Patch

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchMatrix
  FourierPositive FourierTestMargin ExponentialAbsorption ShellScales
open scoped FourierTransform Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

/-- The two patch bounds. The operator integral uses the Euclidean action
of the same weighted matrices as the product integral. -/
def Bounds (T S R C₀ K : ℝ) (G : Source n → Source d) : Prop :=
  let lam := 1 + (S ^ 2)⁻¹
  let F := field T G
  ∀ z w : Source n,
    (∫ p in (ball z (C₀ * R)) ×ˢ (ball w (C₀ * R)),
      traceOverlap lam F p.1 p.2 ∂volume.prod volume) ≤ K * R ^ (2 * n) ∧
    ‖∫ x in ball z (C₀ * R), operator lam F x‖ ≤ K

variable {B H μ : ℝ}

/-- Uniformly over all lift dimensions and all positive radii below the scale. -/
theorem uniform (n : ℕ) (hB : 0 < B) (hκ : 0 < κ) (hH : 0 < H) (C C₀ : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ R : ℝ, 0 < R → R ^ 2 ≤ H * Q → Bounds (Q ^ 2) (width κ Q) R C₀ K G := by
  obtain ⟨L,hL,hgram⟩ := PatchDecay.gram n hB hκ C p
  obtain ⟨A,hA,hb⟩ := PatchRows.bessel n C₀ hH (PatchScale.scale_pos hB hκ) hL
  obtain ⟨V,hV,hvol⟩ := PatchCover.volume_ball n C₀
  let M := A * ((2 : ℝ) ^ n * 2) ^ 2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨1 + A + V * M, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgram,
    eventually_pow_mul_exp_le C p hB] with Q hQ hl hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G hg R hR hr z w
  have hu := PatchVectors.continuous_vector (width κ Q) hg hε
  have h := hb hQ hR hr _ hu (hl hg)
  obtain ⟨ht,ho⟩ := PatchIntegral.estimates hg hε _ hA h z w
  refine ⟨ht.trans ?_, ho.trans (by linarith [mul_nonneg hV hM])⟩
  calc
    volume.real (ball z (C₀ * R)) * M ≤ (V * R ^ (2 * n)) * M :=
      mul_le_mul_of_nonneg_right (hvol hR z) hM
    _ = V * M * R ^ (2 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Both estimates at the offset-one radius in the mean deficit argument. -/
theorem patch33 (n : ℕ) (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (C C₀ : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      Bounds (Q ^ 2) (width κ Q) (Real.sqrt (μ * Q + 1)) C₀ K G := by
  obtain ⟨K,hK,h⟩ := uniform n hB hκ (by positivity : 0 < μ + 1) C C₀ p
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with Q hQ hu
  intro d G hg
  have hq : 0 < Q := by linarith
  apply hu hg _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  linarith

/-- Specialization to the lift hypothesis supplied by Chapter20FirstMoment.centered.
Only positivity of the two scales of the Fourier test is needed here. -/
theorem dimension [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re) (hκ : 0 < κ) (C C₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop, ∀ G : Source n → Source d,
      let Q := dimensionScale n d
      Good (Q ^ 2) (C * Q ^ (2 + 2 * n + 6 * n + 4) * Real.exp (-exponent a * Q)) G →
      Bounds (Q ^ 2) (width κ Q) (Real.sqrt (squaredLength a * Q + 1)) C₀ K G := by
  obtain ⟨K,hK,h⟩ := patch33 n (exponent_pos ha h0) hκ (length_pos ha h0) C C₀
    (2 + 2 * n + 6 * n + 4)
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))).eventually h]
    with d hd
  intro G Q hg
  exact hd hg

end
end SedenionicHopf.Chapter20Patch
