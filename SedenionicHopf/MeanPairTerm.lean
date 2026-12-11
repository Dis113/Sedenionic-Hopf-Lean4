import SedenionicHopf.MeanRemainder
import SedenionicHopf.DualSymbol

/-!
# The spectral pairing for Theorem 20.13
-/

namespace SedenionicHopf.MeanPairTerm

open EuclideanWirtinger GaussianCorrelationConsequences BargmannInput
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Real part of the localized spectrum tested against the thin shell. -/
def integrand {n d : ℕ} (T S R : ℝ) (G : Source n → Source d) (ξ : Source n) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  (MeanRemainder.spectrum T S R G ξ *
    conj ((DualSymbol.cutoff R lam ξ : ℂ) * deconvolved lam (field T G) ξ)).re

end
end SedenionicHopf.MeanPairTerm
