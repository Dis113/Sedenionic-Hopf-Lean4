import SedenionicHopf.Chapter20SliceRestriction
import SedenionicHopf.SliceEnergy
import SedenionicHopf.SliceNormalization
import SedenionicHopf.RestrictInterpolation

/-!
# A single weighted band in the slicing argument

Use the pointwise cap to interpolate the sliced L¹ estimate. The
integral in the center then costs R^(2n), the same power as the
retained window mass on the original band.
-/

namespace SedenionicHopf.SliceBand

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  RestrictEnergy SliceBands Chapter20Restriction RestrictGaussian
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R l j L P V K H F : ℝ} {Φ : Source n → ℂ}

private theorem integrated (hF : 0 ≤ F) (hres : Chapter20SliceRestriction.Estimate n F)
    (hR : 20 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/8)
    (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0)
    (hp : 0 ≤ P) (hcap : ∀ y, energy R Φ (enlarged R l j) y ≤ P) :
    GaussianCapture.mass n * R^(2*n) * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      Real.sqrt (F * (R^(2*n)/R^3) * Real.sqrt (1+j+L) * P) * (R^(2*n) * ∫ x, ‖Φ x‖) +
      32 * (F * (Real.exp (8*π) * R^(2*n) * Real.exp (-π*l*(R^2+L)) * weighted l Φ)) := by
  have hr : 0 < R := by linarith
  have hr' : 10 ≤ R := by linarith
  have ht := (integrability hf hs l).1
  have hi := ParsevalL1.integrable_fourier_norm_sq hf ht
  have hu := (RestrictEnergy.band hr hf hi (enlarged R l j)).1
  have he := (RestrictEnergy.band hr hf hi (outside R l L)).1
  obtain ⟨hm,hmass⟩ := RestrictPhysical.mass hr hf
  have h := RestrictInterpolation.integrate hu hm (he.const_mul F)
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun _ => mul_nonneg hF (integral_nonneg (fun _ => sq_nonneg _)))
    (by positivity : 0 ≤ F * (R^(2*n)/R^3) * Real.sqrt (1+j+L)) hp hcap (by
      intro y
      have hy := RestrictPhysical.integrable R hf y
      exact hres hR hl hl' hj hj' hL hL' hy
        (ParsevalL1.integrable_fourier_norm_sq hy (RestrictPhysical.fourier_integrable hr hf ht y)))
  rw [hmass, ← pow_mul, integral_const_mul] at h
  exact (SliceEnergy.recovery hr' hl hl' hj hf hi).trans (h.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SliceEnergy.tail hr' hl hf hs L) hF) (by norm_num))))

/-- Compared with the planar normalized inequality, the coefficient of
the L¹ term gains the transverse factor R^(2n)/R². -/
theorem contribution (hF : 0 ≤ F) (hres : Chapter20SliceRestriction.Estimate n F)
    (hR : 20 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/8)
    (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (hV : 0 < V) (hK : 0 ≤ K)
    (hcap : ∀ y, energy R Φ (enlarged R l j) y ≤ K * R^(2*n+4) * Real.exp (-π*l*(R^2-j)))
    (hm : weighted l Φ ≤ H * V * R^4) :
    let c := GaussianCapture.mass n
    Real.exp (π*l*(R^2-j)) / (V*R^4) * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      (Real.sqrt (F*K) / c) * (1+j+L)^((1:ℝ)/4) * Real.exp (π*l*(R^2-j)/2) /
        R^((3:ℝ)/2) * ((R^(2*n)/R^2) * ((∫ x, ‖Φ x‖) / V)) +
      (32 * F * Real.exp (8*π) * H / c) * Real.exp (-π*l*(j+L)) := by
  have hr : 0 < R := by linarith
  have hp : 0 ≤ K * R^(2*n+4) * Real.exp (-π*l*(R^2-j)) := by positivity
  exact SliceNormalization.bound n (GaussianCapture.mass_pos n) (Real.exp_pos _) hF hr hj
    (by linarith : 0 ≤ L) hp (integral_nonneg fun _ => norm_nonneg _) hV hK le_rfl hm
    (integrated hF hres hR hl hl' hj hj' hL hL' hf hs hp hcap)

end
end SedenionicHopf.SliceBand
