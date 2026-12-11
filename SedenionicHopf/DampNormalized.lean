import SedenionicHopf.DampPackets
import SedenionicHopf.DampSum

/-!
# Restoring the exact normalization of the thin bands
-/

namespace SedenionicHopf.DampNormalized

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

open RestrictBands

/-- Compare the unit-band integral of the rescaled test with the
quantity appearing in (need33). This identity also accounts for R⁻⁴. -/
theorem identities {R l V : ℝ} {i : ℕ} {Φ : E → ℂ} {f : L²}
    (hl : 1 ≤ l) (hi : (i:ℝ) ≤ R^2/2)
    (hf : ∀ᵐ ξ, ‖fourier f ξ‖^2 =
      Real.exp (π*(l*Real.sqrt (R^2-i))^2/l) / R^4 * ‖𝓕 Φ ξ‖^2) :
    factor R (l*Real.sqrt (R^2-i)) l = Real.exp (π*l*(R^2-i)/2)/R^2 ∧
    (∫ ξ in thin R l i, ‖fourier f ξ‖^2) / V = Chapter20Need.part R l V Φ i := by
  have hp := zero_lt_one.trans_le hl
  have he : π*(l*Real.sqrt (R^2-i))^2/l = π*l*(R^2-i) := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    field_simp
    ring
  constructor
  · rw [factor,mul_comm 2 l,← div_div,he]
  · rw [integral_congr_ae (ae_restrict_of_ae hf),integral_const_mul,he,Chapter20Need.part]
    ring

end
end SedenionicHopf.DampNormalized
