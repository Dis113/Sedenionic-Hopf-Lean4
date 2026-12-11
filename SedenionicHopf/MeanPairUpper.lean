import SedenionicHopf.Chapter20Dual
import SedenionicHopf.MeanPairTerm

/-!
# Physical upper bound for the pairing in Theorem 20.13

Fourier Fubini only needs the L¹ witness from the window estimate and
the integrable frequency cutoff of the deconvolved trace.
-/

namespace SedenionicHopf.MeanPairUpper

open MeasureTheory Metric Filter EuclideanWirtinger FourierPositive BargmannInput Chapter20Dual MeanRemainder
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S R ε : ℝ} {G : Source n → Source d}

private theorem exchange {f g : Source n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * conj (g ξ)) = ∫ x, f x * conj (𝓕⁻ g x) := by
  have hflip : (innerₗ (Source n)).flip = innerₗ (Source n) := by
    ext x y
    exact real_inner_comm x y
  have hc : Integrable (fun ξ => conj (g ξ)) := by
    refine hg.norm.mono'
      (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with x
    simp
  have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Source n))
    Real.continuous_fourierChar continuous_inner hf hc
  rw [hflip] at ht
  change (∫ ξ, 𝓕 f ξ * conj (g ξ)) = ∫ x, f x * 𝓕 (fun ξ => conj (g ξ)) x at ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards with x
  rw [← transform_volume, transform_eq, Real.fourierIntegralInv_eq, ← integral_conj]
  simp only [Circle.smul_def, smul_eq_mul, phase, map_mul]

/-- The real spectral pairing is at most the L¹ norm times a pointwise
bound on the inverse Fourier transform. -/
theorem testing {f g : Source n → ℂ} {A : ℝ}
    (hf : Integrable f) (hc : Continuous g) (hs : HasCompactSupport g)
    (h : ∀ x, ‖𝓕⁻ g x‖ ≤ A) :
    (∫ ξ, (𝓕 f ξ * conj (g ξ)).re) ≤ A * ∫ x, ‖f x‖ := by
  have hfc : Continuous (𝓕 f) := continuous_transform hf
  have hcc : Continuous (fun ξ => conj (g ξ)) := continuous_star.comp hc
  have hsc : HasCompactSupport (fun ξ => conj (g ξ)) := hs.comp_left (map_zero _)
  have hi : Integrable (fun ξ => 𝓕 f ξ * conj (g ξ)) :=
    (hfc.mul hcc).integrable_of_hasCompactSupport hsc.mul_left
  refine (show (∫ ξ, (𝓕 f ξ * conj (g ξ)).re) = (∫ ξ, 𝓕 f ξ * conj (g ξ)).re from
    integral_re hi).trans_le ?_
  rw [exchange hf (hc.integrable_of_hasCompactSupport hs), ← integral_const_mul]
  refine (Complex.re_le_norm _).trans (norm_integral_le_of_norm_le (hf.norm.const_mul A) ?_)
  filter_upwards with x
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem upper {Φ : Source n → ℂ} {A : ℝ}
    (hr : 1 ≤ R) (hS : 1 ≤ S) (hg : Good T ε G) (hε : ε ≤ 1)
    (hi : Integrable Φ) (he : 𝓕 Φ = spectrum T S R G)
    (h : ∀ z, ‖𝓕⁻ (localized T S R G) z‖ ≤ A) :
    (∫ ξ, MeanPairTerm.integrand T S R G ξ) ≤ A * ∫ x, ‖Φ x‖ := by
  obtain ⟨hc,hs⟩ := regular hr hS hg hε
  have hu := testing hi hc hs h
  rw [he] at hu
  exact hu

end
end SedenionicHopf.MeanPairUpper
