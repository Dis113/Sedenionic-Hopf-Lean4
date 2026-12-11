import SedenionicHopf.PatchScale
import SedenionicHopf.PatchMatrix
import SedenionicHopf.PatchPolarization

/-!
# Local Gaussian decay of the actual Bargmann correlation

The central part follows from polarization of the original lift and the
Bargmann approximation. If either point is outside the central ball, its
window factor suffices by itself. This avoids an inversion of the Fourier
transform and does not require a comparison between κ and B.
-/

namespace SedenionicHopf.PatchDecay

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchVectors PatchScale
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

private theorem inner_perturb (u v a b : Source d) :
    ‖⟪u, v⟫_ℂ‖ ≤ ‖⟪a, b⟫_ℂ‖ + ‖u - a‖ * ‖v‖ + ‖a‖ * ‖v - b‖ := by
  have he : ⟪u, v⟫_ℂ = ⟪a, b⟫_ℂ + ⟪u - a, v⟫_ℂ + ⟪a, v - b⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _)))
    (norm_inner_le_norm _ _))

private theorem remove_damp (T S : ℝ) (G : Source n → Source d) (x y : Source n) :
    ‖⟪vector T S G x, vector T S G y⟫_ℂ‖ ≤
      ‖⟪raw (extension T G) x, raw (extension T G) y⟫_ℂ‖ := by
  have hx : 0 ≤ damp S x := Real.exp_nonneg _
  have hy : 0 ≤ damp S y := Real.exp_nonneg _
  rw [vector, vector, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  simp only [norm_mul, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hx,
    Real.norm_of_nonneg hy]
  exact (mul_le_of_le_one_left (by positivity) (damp_le S x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (damp_le S y))

private theorem center {K : ℝ} (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ)
    {x y : Source n} (hx : x ∈ ball (0 : Source n) (T / 4))
    (hy : y ∈ ball (0 : Source n) (T / 4))
    (ht : Real.exp (-π * T ^ 2 / 16) ≤ Real.exp (-π * ‖x - y‖ ^ 2 / 2))
    (hp : ‖⟪raw G x, raw G y⟫_ℂ‖ ≤ K * Real.exp (-π * ‖x - y‖ ^ 2 / 2)) :
    ‖⟪vector T S G x, vector T S G y⟫_ℂ‖ ≤
      (K + 2 * 4 ^ n * 2 * (2 ^ n * 2 + 2)) * Real.exp (-π * ‖x - y‖ ^ 2 / 2) := by
  have h₁ : ‖raw (extension T G) y‖ ≤ 2 ^ n * 2 := by
    rw [raw_norm]; exact weighted_extension hg hε y
  have h₂ : ‖raw G x‖ ≤ 2 := by
    rw [raw_norm]; exact weighted_le hg hε (ball_subset_ball (by linarith) hx)
  refine (remove_damp T S G x y).trans ((inner_perturb _ _ (raw G x) (raw G y)).trans ?_)
  have hs := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 : ℝ) * 4 ^ n * 2)
  have h₃ := mul_le_mul ((raw_approx hT hg hε hx).trans hs) h₁ (norm_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₂ ((raw_approx hT hg hε hy).trans hs) (norm_nonneg _) (by norm_num)
  refine (add_le_add (add_le_add hp h₃) h₄).trans_eq ?_
  ring

variable {B : ℝ}

/-- A uniform Gaussian bound at small separations, without a restriction on the midpoint. -/
theorem gram (n : ℕ) (hB : 0 < B) (hκ : 0 < κ) (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ x y, ‖x - y‖ ≤ scale B κ * Real.sqrt Q →
        ‖⟪vector (Q ^ 2) (width κ Q) G x, vector (Q ^ 2) (width κ Q) G y⟫_ℂ‖ ≤
          K * Real.exp (-π * ‖x - y‖ ^ 2 / 2) := by
  obtain ⟨K, hK, hnear⟩ := PatchPolarization.near hB C p
  let A := K + 2 * 4 ^ n * 2 * (2 ^ n * 2 + 2)
  let D := ((2 : ℝ) ^ n * 2) ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨A + D, add_nonneg hA hD, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hnear,
    ExponentialAbsorption.eventually_pow_mul_exp_le C p hB] with Q hQ hp hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G hg
  have hq : 0 < Q := by linarith
  let u := vector (Q ^ 2) (width κ Q) G
  have hout (x y : Source n) (hx : x ∉ ball (0 : Source n) (Q ^ 2 / 4))
      (h : ‖x - y‖ ≤ scale B κ * Real.sqrt Q) :
      ‖⟪u x, u y⟫_ℂ‖ ≤ (A + D) * Real.exp (-π * ‖x - y‖ ^ 2 / 2) := by
    have hm := (norm_vector_le (width κ Q) hg hε x).trans
      (mul_le_mul_of_nonneg_right (exterior hκ hq (norm_nonneg _) h hx) (by positivity))
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hm (uniform_norm (width κ Q) hg hε y)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [show Real.exp (-π * ‖x - y‖ ^ 2 / 2) * (2 ^ n * 2) * (2 ^ n * 2) =
      D * Real.exp (-π * ‖x - y‖ ^ 2 / 2) by unfold D; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.exp_nonneg _)
  intro x y h
  by_cases hx : x ∈ ball (0 : Source n) (Q ^ 2 / 4)
  · by_cases hy : y ∈ ball (0 : Source n) (Q ^ 2 / 4)
    · have h' := h.trans (mul_le_mul_of_nonneg_right
        (show scale B κ ≤ Real.sqrt (B / (4 * π)) from min_le_left _ _) (Real.sqrt_nonneg Q))
      exact (center (by positivity) hg hε _ hx hy (truncation hQ (norm_nonneg _) h)
        (hp hg x hx y hy h')).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (Real.exp_nonneg _))
    · rw [norm_inner_symm, norm_sub_rev]
      exact hout y x hy (by rwa [norm_sub_rev])
  · exact hout x y hx h

/-- Pointwise form for the phased kernel K used in the inverse Fourier argument. -/
theorem kernel (n : ℕ) (hB : 0 < B) (hκ : 0 < κ) (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-B * Q)) G →
      ∀ x h, ‖h‖ ≤ scale B κ * Real.sqrt Q →
        ‖correlation (ComplexStructure.canonical n) (1 + (width κ Q ^ 2)⁻¹)
          (field (Q ^ 2) G) h x‖ ≤ K * Real.exp (-π * ‖h‖ ^ 2 / 2) := by
  obtain ⟨K, hK, hg⟩ := gram n hB hκ C p
  refine ⟨K, hK, ?_⟩
  filter_upwards [hg] with Q hQ
  intro d G hG x h hh
  have he : (x + (1 / 2 : ℝ) • h) - (x - (1 / 2 : ℝ) • h) = h := by module
  have hu := hQ hG (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h) (by rwa [he])
  rw [he] at hu
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), correlation_norm_sq, PatchMatrix.overlap_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hu 2

end
end SedenionicHopf.PatchDecay
