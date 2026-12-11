import SedenionicHopf.CapBand
import SedenionicHopf.CapSpectrum
import SedenionicHopf.Chapter20RestrictionTransfer

/-!
# The uniform local cap for Theorem 20.14

Apply the weighted spectrum estimate for the localized trace and
the cutoff error before choosing the center or the annulus index.
-/

namespace SedenionicHopf.Chapter20LocalCap

open MeasureTheory Filter EuclideanWirtinger Chapter20RestrictionTransfer
  BargmannLinearization RestrictGaussian
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private CapCutoff.scales from SedenionicHopf.CapCutoff

/-- Equation `caplocal33` for every lift and every integrable witness
with the prescribed spectrum. -/
theorem localCap {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (C : ℝ) :
    LocalCap B κ μ C := by
  obtain ⟨A,hA,ha⟩ := CapSpectrum.bound 1 hB hκ hμ C 14
  obtain ⟨K,hK,hk⟩ := CapCutoff.error hB hκ hμ C
  obtain ⟨V,hV,hv⟩ := PatchCover.volume_ball 1 2
  refine ⟨2 * (V * K + Real.exp (22*π) * A), by positivity, ?_⟩
  filter_upwards [ha,hk,CapCutoff.scales hκ hμ,
    ExponentialAbsorption.eventually_pow_mul_exp_le C 14 hB] with Q hw he hs hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G Φ S R l hg hf hΦ i hi y
  obtain ⟨hr,hR,_,_,hu,_⟩ := hs
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  let b := fun x => (traceDensity (Q^2) S G x : ℂ)
  have hb : Integrable b := (Chapter20GaussianCorrelation.integrable_density
    (ComplexStructure.canonical 1) (zero_lt_one.trans_le hl)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε)).ofReal
  have hc : Continuous (𝓕 (localize R b y)) :=
    FourierPositive.continuous_transform (RestrictPhysical.integrable R hb y)
  exact CapBand.bound hr hR hl hu (Nat.cast_nonneg i) hi hK (hv hr 0) hc
    (hw hg y) (he hg hf hΦ i hi y)

end
end SedenionicHopf.Chapter20LocalCap
