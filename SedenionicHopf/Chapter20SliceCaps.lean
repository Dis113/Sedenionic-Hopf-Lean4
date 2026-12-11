import SedenionicHopf.SliceCapBand
import SedenionicHopf.CapSpectrum
import SedenionicHopf.Chapter20GlobalPatch
import SedenionicHopf.SliceGlobalSpectrum

/-!
# Uniform local and global estimates for Corollary 20.15

Apply the weighted spectrum estimate for the localized trace and
the cutoff error before choosing the center or the annulus index.
The global bound uses the same witness with the same error exponent.
-/

namespace SedenionicHopf.Chapter20SliceCaps

open MeasureTheory Filter EuclideanWirtinger Chapter20Restriction
  WindowDecay BargmannInput ExponentialAbsorption RestrictEnergy
  BargmannLinearization RestrictGaussian
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private SliceCutoff.scales from SedenionicHopf.SliceCutoff

/-- Equation `caplocal33` for every lift and every integrable witness
with the prescribed spectrum. -/
theorem localCap (n : ℕ) [NeZero n] {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∀ i : ℕ, (i : ℝ) ≤ R^2/2 → ∀ y,
        energy R Φ (enlarged R l i) y ≤ K * R^(2*n+4) * Real.exp (-π*l*(R^2-i)) := by
  obtain ⟨A,hA,ha⟩ := CapSpectrum.bound n hB hκ hμ C p
  obtain ⟨K,hK,hk⟩ := SliceCutoff.error n hB hκ hμ C p
  obtain ⟨V,hV,hv⟩ := PatchCover.volume_ball n 2
  refine ⟨2 * (V * K + Real.exp (22*π) * A), by positivity, ?_⟩
  filter_upwards [ha,hk,SliceCutoff.scales n hκ hμ,
    ExponentialAbsorption.eventually_pow_mul_exp_le C p hB] with Q hw he hs hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G Φ S R l hg hf hΦ i hi y
  obtain ⟨hr,hR,_,_,hu,_⟩ := hs
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  let b := fun x => (traceDensity (Q^2) S G x : ℂ)
  have hb : Integrable b := (Chapter20GaussianCorrelation.integrable_density
    (ComplexStructure.canonical n) (zero_lt_one.trans_le hl)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε)).ofReal
  have hc : Continuous (𝓕 (localize R b y)) :=
    FourierPositive.continuous_transform (RestrictPhysical.integrable R hb y)
  exact SliceCapBand.bound hr hR hl hu (Nat.cast_nonneg i) hi hK (hv hr 0) hc
    (hw hg y) (he hg hf hΦ i hi y)

/-- The global hypothesis of the restriction transfer, uniform in the lift. -/
theorem globalMass (n : ℕ) [NeZero n] {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      (∫ ξ, Real.exp (π * ‖ξ‖^2 / l) * ‖𝓕 Φ ξ‖^2) ≤ H * (S^2/2)^n * R^4 := by
  obtain ⟨A,hA,h⟩ := Chapter20GlobalPatch.patchglobal33 n hB hκ hμ C p
  refine ⟨2*A+2*2^n, by positivity, ?_⟩
  filter_upwards [h, width_large hκ, eventually_gt_atTop (0 : ℝ),
    eventually_pow_mul_exp_le C p hB] with Q hp hs hq hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G Φ S R l hg _ he
  have hi := Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
    (ComplexStructure.canonical n) (by unfold l; positivity : 0 < l)
    (G := fun w j => G w j) (BargmannInput.integrable hg hε) (sq_nonneg Q)
  have hm := hp hg
  exact SliceGlobalSpectrum.transfer hs (by unfold R; positivity : 0 < R) he hi hm

end
end SedenionicHopf.Chapter20SliceCaps
