import SedenionicHopf.RestrictBands
import SedenionicHopf.RestrictInterpolation
import SedenionicHopf.RestrictNormalization
import SedenionicHopf.MeanRemainder

/-!
# The contribution of a single annulus to Theorem 20.14

The remaining local cap and global weighted mass estimates are inputs
to the normalized bound. The spectral support requirement follows from
the multiplier used in the first-moment theorem.
-/

namespace SedenionicHopf.Chapter20Band

open MeasureTheory EuclideanWirtinger RestrictEnergy RestrictBands Chapter20Restriction
  RestrictGaussian
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R l j L P V K H : ℝ} {Φ : Source 1 → ℂ}

/-- The frequency cutoff of the first-moment witness confines the spectrum
to the ball of radius 2R. -/
theorem supported {d : ℕ} {G : Source 1 → Source d} {T S : ℝ}
    (hr : 0 < R) (he : 𝓕 Φ = MeanRemainder.spectrum T S R G) (η : Source 1)
    (hη : 2*R < ‖η‖) : 𝓕 Φ η = 0 := by
  have h : MeanCutoff.m (R⁻¹ • η) = 0 := by
    by_contra hn
    have hu := (MeanCutoff.support 1 (subset_tsupport _ hn)).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), inv_mul_lt_iff₀ hr] at hu
    linarith
  simp only [he, MeanRemainder.spectrum, MeanMultiplier.band, h,
    Complex.ofReal_zero, zero_mul, mul_zero]

/-- Recover the original band, interpolate against the local cap and
estimate the exterior cost by the global weighted energy. -/
theorem integrated (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0)
    (hp : 0 ≤ P) (hcap : ∀ y, energy R Φ (enlarged R l j) y ≤ P) :
    (1/2 - 1/(4*π)) * R^2 * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      Real.sqrt (640000 * Real.sqrt (1+j+L) / R * P) * (R^2 * ∫ x, ‖Φ x‖) +
      32 * (Real.exp (8*π) * R^2 * Real.exp (-π*l*(R^2+L)) * weighted l Φ) := by
  have hr : 0 < R := by linarith
  have ht := (integrability hf hs l).1
  have hi := ParsevalL1.integrable_fourier_norm_sq hf ht
  have hu := (RestrictEnergy.band hr hf hi (enlarged R l j)).1
  have he := (RestrictEnergy.band hr hf hi (outside R l L)).1
  obtain ⟨hm,hmass⟩ := RestrictPhysical.mass hr hf
  have hL₀ : 0 ≤ L := by linarith
  have hd : Module.finrank ℝ (Source 1) = 2 := (BargmannInput.dim 1).trans (by norm_num)
  have h := RestrictInterpolation.integrate hu hm he
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (by positivity : 0 ≤ 640000 * Real.sqrt (1+j+L) / R) hp hcap (by
      intro y
      have hy := RestrictPhysical.integrable R hf y
      exact integrable_bound hd hR hl hl' hj hj' hL hL' hy
        (ParsevalL1.integrable_fourier_norm_sq hy (RestrictPhysical.fourier_integrable hr hf ht y)))
  rw [hmass,pow_one] at h
  exact (recovery hR hl hl' hj hf hi).trans (h.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail hR hl hf hs L) (by norm_num))))

/-- Normalized contribution to equation `need33` before multiplication by
j+1. The two input bounds correspond to the local cap and the global
weighted mass, with independent constants K and H. -/
theorem contribution (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (hf : Integrable Φ) (hs : ∀ η, 2*R < ‖η‖ → 𝓕 Φ η = 0) (hV : 0 < V) (hK : 0 ≤ K)
    (hcap : ∀ y, energy R Φ (enlarged R l j) y ≤ K * R^6 * Real.exp (-π*l*(R^2-j)))
    (hm : weighted l Φ ≤ H * V * R^4) :
    let c := 1/2 - 1/(4*π)
    Real.exp (π*l*(R^2-j)) / (V*R^4) * (∫ η in thin R l j, ‖𝓕 Φ η‖^2) ≤
      (800 * Real.sqrt K / c) * (1+j+L)^((1:ℝ)/4) * Real.exp (π*l*(R^2-j)/2) /
        R^((3:ℝ)/2) * ((∫ x, ‖Φ x‖) / V) +
      (32 * Real.exp (8*π) * H / c) * Real.exp (-π*l*(j+L)) := by
  have hr : 0 < R := by linarith
  have hp : 0 ≤ K * R^6 * Real.exp (-π*l*(R^2-j)) := by positivity
  exact RestrictNormalization.bound RestrictRetention.coefficient_pos (Real.exp_pos _) hr hj
    (by linarith : 0 ≤ L) hp (integral_nonneg fun _ => norm_nonneg _) hV hK le_rfl hm
    (integrated hR hl hl' hj hj' hL hL' hf hs hp hcap)

end
end SedenionicHopf.Chapter20Band
