import SedenionicHopf.GlobalSpectrum
import SedenionicHopf.Chapter20GlobalPatch
import SedenionicHopf.Chapter20RestrictionTransfer

/-!
# Global weighted energy of the planar band multiplier
-/

namespace SedenionicHopf.Chapter20GlobalMass

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  WindowDecay ExponentialAbsorption Chapter20RestrictionTransfer
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The global hypothesis of the restriction transfer, uniform in the lift. -/
theorem globalMass {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) : GlobalMass B κ μ C := by
  obtain ⟨A,hA,h⟩ := Chapter20GlobalPatch.patchglobal33 1 hB hκ hμ C 14
  refine ⟨2*A+4, by positivity, ?_⟩
  filter_upwards [h, width_large hκ, eventually_gt_atTop (0 : ℝ),
    eventually_pow_mul_exp_le C 14 hB] with Q hp hs hq hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G Φ S R l hg _ he
  have hi := Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
    (ComplexStructure.canonical 1) (by unfold l; positivity : 0 < l)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε) (sq_nonneg Q)
  have hm := hp hg
  simp only [pow_one] at hm
  exact GlobalSpectrum.transfer hs (by unfold R; positivity : 0 < R) he hi hm

end
end SedenionicHopf.Chapter20GlobalMass
