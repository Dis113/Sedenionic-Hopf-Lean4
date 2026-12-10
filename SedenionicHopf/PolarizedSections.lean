import SedenionicHopf.PolarizedDecomposition
import SedenionicHopf.PolarizedReproduction
import SedenionicHopf.PolarizedUnfolding
import SedenionicHopf.PolarizedTrace
import SedenionicHopf.PolarizedHolomorphic

/-!
# Reproduction, idempotence and the finite theta lift

The kernel reproduces each entire section on the actual half-open cell.
In particular it reproduces its holomorphic columns, so that the finite
decomposition follows by subtracting one column at a time. No compactness
theorem for a space of holomorphic functions is needed.
-/

namespace SedenionicHopf.PolarizedSections

open MeasureTheory EuclideanWirtinger PolarizedMultiplier PolarizedKernel
  PolarizedDiagonal PolarizedSpan
open scoped InnerProductSpace Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n q : ℕ}
  (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}

theorem reproduce (hq : 0 < q) (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    {f : Source n → ℂ} (hd : Differentiable ℂ f)
    (hf : ∀ r x, f (x + point b r) = multiplier q b B r x * f x) (z : Source n) :
    (∫ x in ZSpan.fundamentalDomain b, kernel n q b B z x * f x *
      (Real.exp (-π*q*‖x‖^2) : ℂ)) = f z := by
  have hi := PolarizedReproduction.integrable_integrand hq hd.continuous hf z
  exact (PolarizedUnfolding.unfold_kernel n q b hB volume f hf z hi).trans
    (PolarizedReproduction.reproduce hq hd hf z)

variable [Nonempty ι]

theorem entire_column (hq : 0 < q) (B : ι → ι → ℤ) (w : Source n) :
    Differentiable ℂ (fun z => kernel n q b B z w) := by
  obtain ⟨_, _, hp, hm⟩ := exists_minimum b
  exact PolarizedHolomorphic.differentiable_kernel n hq B hp hm w

theorem idempotent (hq : 0 < q) (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (x y : Source n) :
    (∫ z in ZSpan.fundamentalDomain b, (Real.exp (-π * q * ‖z‖ ^ 2) : ℂ) *
      kernel n q b B x z * kernel n q b B z y) = kernel n q b B x y := by
  refine Eq.trans ?_ (reproduce b hq hB (entire_column b hq B y)
    (fun r z => kernel_translate n q hB z y r) x)
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- The finite decomposition of the real diagonal on a unit cell.
The number of columns will be inferred from the trace. -/
theorem decomposition (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) (q : ℕ) (hq : 0 < q) :
    HasDecomposition q b B (ZSpan.fundamentalDomain b) :=
  PolarizedDecomposition.of_idempotent hq (fundamental_domain b volume).2.2.1
    ((PolarizedTrace.integral_normalizedDiagonal n hq b hB volume).trans hvol)
    (entire_column b hq B) (idempotent b hq hB)

end
end SedenionicHopf.PolarizedSections
