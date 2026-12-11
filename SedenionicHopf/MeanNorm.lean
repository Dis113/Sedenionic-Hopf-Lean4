import SedenionicHopf.WindowSymbol

/-!
# Inverse Fourier bounds in the first-moment argument

A witness is an integrable function with the prescribed Fourier transform.
Keeping the witness avoids any regularity assumption on its inverse integral.
-/

namespace SedenionicHopf.MeanNorm

open MeasureTheory EuclideanWirtinger
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {g h : Source n → ℂ} {A B : ℝ}

def Bound (g : Source n → ℂ) (A : ℝ) : Prop :=
  ∃ f : Source n → ℂ, Integrable f ∧ 𝓕 f = g ∧ (∫ x, ‖f x‖) ≤ A

end
end SedenionicHopf.MeanNorm
