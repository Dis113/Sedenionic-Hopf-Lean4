import SedenionicHopf.DualSymbol
import SedenionicHopf.MeanCutoff
import SedenionicHopf.GaussianWindowFourier

/-!
# The Gaussian term in the mean comparison for Theorem 20.13
-/

namespace SedenionicHopf.MeanGaussianTerm

open EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The spectral energy of the pure window on the localized shell. -/
def error {n : ℕ} (S R : ℝ) (ξ : Source n) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  MeanCutoff.m (R⁻¹ • ξ) * DualSymbol.cutoff R lam ξ *
    Real.exp (π * ‖ξ‖ ^ 2 / (2 * lam)) *
      ‖𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2

end
end SedenionicHopf.MeanGaussianTerm
