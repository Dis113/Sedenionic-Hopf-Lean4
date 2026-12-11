import SedenionicHopf.DampNormalized

/-!
# Normalizing the moment of the band witness in Corollary 20.20

Construct one Hilbert space representative with the physical moment
and both Fourier identities needed by the cap and tail estimates.
-/

namespace SedenionicHopf.MomentBandNorm

open MeasureTheory Filter EuclideanWirtinger OuterProjectionFourier DampPlateau
  Chapter20Directional
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

theorem normalized {R V p : ℝ} {Φ : E → ℂ} (hR : 0 < R) (hV : 0 < V)
    (hp : 0 < p) (r l : ℝ) (hi : Integrable Φ)
    (hs : ∀ ξ, 2*R < ‖ξ‖ → 𝓕 Φ ξ = 0) (hΦ : MemLp Φ (ENNReal.ofReal p) volume) :
    ∃ f : L², Integrable (fun x => ‖f x‖^p) ∧
      eta V p f = factor R r l * ((eLpNorm Φ (ENNReal.ofReal p) volume).toReal / V^(1/p)) ∧
      (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
      (∀ᵐ ξ, ‖fourier f ξ‖^2 = Real.exp (π*r^2/l) / R^4 * ‖𝓕 Φ ξ‖^2) := by
  obtain ⟨u,hu,ht⟩ := DampWitness.lift hi (ParsevalL1.integrable_fourier_norm_sq hi
    (RestrictBands.integrability hi hs l).1)
  let c := (factor R r l : ℂ)
  have hk : 0 ≤ factor R r l := by unfold factor; positivity
  have hn : ‖c‖ = factor R r l := by
    unfold c
    rw [Complex.norm_real,Real.norm_of_nonneg hk]
  have he : ∀ᵐ ξ, fourier (c • u) ξ = c * 𝓕 Φ ξ := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (fourier u),ht] with ξ hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul]
  have hg : (fun x => ‖(c • u) x‖^p) =ᵐ[volume]
      fun x => factor R r l ^ p * ‖Φ x‖^p := by
    filter_upwards [Lp.coeFn_smul c u,hu] with x hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul,norm_mul,hn,Real.mul_rpow hk (norm_nonneg _)]
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpow : Integrable (fun x => ‖Φ x‖^p) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hΦ.integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  refine ⟨c • u,(hpow.const_mul _).congr hg.symm,?_,he,?_⟩
  · have hm : 0 ≤ ∫ x, ‖Φ x‖^p := integral_nonneg fun _ => by positivity
    rw [eta, integral_congr_ae hg, integral_const_mul,
      Real.mul_rpow (by positivity) hm, ← Real.rpow_mul hk,
      show p*(1/p) = 1 by field_simp, Real.rpow_one,
      hΦ.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity),
      neg_div, Real.rpow_neg hV.le, one_div]
    ring
  · filter_upwards [he] with ξ h
    rw [h,norm_mul,mul_pow,hn,DampWitness.sq_factor]

end
end SedenionicHopf.MomentBandNorm
