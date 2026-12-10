import SedenionicHopf.ShellCorrection
import SedenionicHopf.ShellMatrixTest

/-!
# Testing the exact matrix correlation at the shell radius

Normalize the retained scalar contribution by the window volume.
Removing the convolution only costs an explicit inverse quadratic term.
-/

namespace SedenionicHopf.ShellTestedMass

open MeasureTheory FourierScaling FourierPositive GaussianCorrection
  GaussianCorrectionMass EuclideanWirtinger GaussianCorrelationConsequences
  BargmannInput BargmannLinearization
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d k : ℕ} {G : Source n → Source d} {a : SchwartzMap (Source n) ℂ}
  {Q T S R ε κ μ : ℝ}

/-- The scalar Fourier contribution of the corrected test. -/
def scalar (a : SchwartzMap (Source n) ℂ) (G : Source n → Source d)
    (T S R : ℝ) (hR : 0 < R) (k : ℕ) : ℝ :=
  let φ := corrected (dilate a R hR) (1 + (S ^ 2)⁻¹) k
  let b := traceDensity T S G
  ((S ^ 2 / 2) ^ n)⁻¹ * ∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (b x : ℂ)) ξ‖ ^ 2

/-- Real tested mass with the Fourier-side sign evaluated at -Jξ/(λR). -/
def tested (a : SchwartzMap (Source n) ℂ) (G : Source n → Source d)
    (T S R : ℝ) (hR : 0 < R) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  let D := deconvolved lam (field T G)
  (lam ^ n)⁻¹ * ((S ^ 2 / 2) ^ n)⁻¹ *
    (∫ ξ, (dilate a R hR (-((1 / lam) • (ComplexStructure.canonical n).J ξ))).re * ‖D ξ‖ ^ 2)

/-- Finite-scale scalar contribution for the literal matrix of the lift. -/
theorem transfer [NeZero d] (ha : HasNonnegativeFourier a)
    (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1)
    (hS : 1 ≤ S) (hs : S ^ 2 = κ ^ 2 * Q ^ 3) (hQ : 1 ≤ Q)
    (hμ : 0 < μ) (hR : 0 < R) (hr : μ * Q ≤ R ^ 2) (hk : 3 * n + 1 ≤ k) :
    (d : ℝ)⁻¹ * scalar a G T S R hR k ≤
      tested a G T S R hR + coefficient a n k κ μ / Q ^ 2 := by
  let lam := 1 + (S ^ 2)⁻¹
  have hl : 0 < lam := by unfold lam; positivity
  have ht := ShellMatrixTest.test (ComplexStructure.canonical n) hl hT
    (G := fun w j => G w j) (BargmannInput.integrable hg hε)
    (GaussianCorrection.positive (dilate_hasNonnegativeFourier ha R hR) hl k)
  unfold scalar
  dsimp only
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ ((S ^ 2 / 2) ^ n)⁻¹)).trans
    (ShellCorrection.remove ha hT hg hε hS hs hQ hμ hR hr hk)

end
end SedenionicHopf.ShellTestedMass
