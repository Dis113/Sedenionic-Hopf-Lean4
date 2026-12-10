import SedenionicHopf.Chapter20Hexagonal
import SedenionicHopf.Chapter20SpecialLattices
import SedenionicHopf.FourierScaling

/-!
# The two sides of Theorem 20.1

All three lower limits are unconditional. The limit theorem takes only
Fourier witnesses, with the high-dimensional tests stated at their
original radii. Their rescaling and the three exponents are proved here.
-/

namespace SedenionicHopf.Chapter20SharpRates

open Filter EuclideanWirtinger ProjectiveCapacity ExponentialAbsorption
  FourierPositive FourierScaling FourierTestMargin Chapter20SpecialLattices
open scoped Topology FourierTransform Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def rateSequence (n d : ℕ) : ℝ :=
  -Real.log (1 - capacity n d) / dimensionScale n d

theorem lower_limits :
    π / √3 ≤ liminf (rateSequence 1) atTop ∧
    π ≤ liminf (rateSequence 4) atTop ∧
    2 * π ≤ liminf (rateSequence 12) atTop := by
  refine ⟨?_, e8_liminf, leech_liminf⟩
  unfold rateSequence
  simpa [dimensionScale] using Chapter20Hexagonal.planar_liminf

/-- Data for the planar test at radius one and the sharp lattice tests
at their natural radii. The last argument is the ratio at the origin. -/
def Test (n : ℕ) (radius ratio : ℝ) : Prop :=
  ∃ g : SchwartzMap (Source n) ℂ, HasNonnegativeFourier g ∧ 0 < (𝓕 g 0).re ∧
    (∀ x, (g x).im = 0) ∧ (∀ x, radius ≤ ‖x‖ → (g x).re ≤ 0) ∧
    (g 0).re = ratio * (𝓕 g 0).re

theorem rescale {n : ℕ} [NeZero n] {μ : ℝ} (hp : 0 < μ) (h : Test n (√μ) 1) :
    ∃ a : SchwartzMap (Source n) ℂ, HasNonnegativeFourier a ∧ 0 < (𝓕 a 0).re ∧
      (∀ x, (a x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) ∧
      exponent a = π * μ / 2 := by
  obtain ⟨g, hg, h0, hr, hs, he⟩ := h
  have ht : 0 < (√μ)⁻¹ := by positivity
  refine ⟨dilate g _ ht, dilate_hasNonnegativeFourier hg _ ht,
    fourier_dilate_zero_pos h0 _ ht, dilate_real hr _ ht, ?_, ?_⟩
  · intro x hx
    rw [dilate_apply, inv_inv]
    apply hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hx
  · have hdim : Module.finrank ℝ (Source n) = 2 * n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
        Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    rw [exponent, dilate_zero, fourier_dilate_zero, Complex.smul_re, smul_eq_mul,
      hdim, inv_pow, pow_mul, Real.sq_sqrt hp.le, he, one_mul,
      show (𝓕 g 0).re / ((μ ^ n)⁻¹ * (𝓕 g 0).re) = μ ^ n by field_simp,
      one_div, Real.pow_rpow_inv_natCast hp.le (NeZero.ne n)]
    ring

theorem planar_limit (h : Test 1 1 (2 / √3)) :
    Tendsto (rateSequence 1) atTop (𝓝 (π / √3)) := by
  obtain ⟨a, ha, h0, hr, hs, he⟩ := h
  have hb : exponent a = π / √3 := by
    rw [exponent, he, mul_div_cancel_right₀ _ h0.ne']
    norm_num
    ring
  unfold rateSequence
  simpa [dimensionScale] using
    Chapter20Hexagonal.planar_limit_of_test ha h0 hr hs hb

theorem e8_limit (h : Test 4 (√2) 1) : Tendsto (rateSequence 4) atTop (𝓝 π) := by
  obtain ⟨a, ha, h0, hr, hs, he⟩ := rescale (by norm_num : (0 : ℝ) < 2) h
  have ht := Chapter20Lattice.limit_of_test PolarizedE8Basis.basis PolarizedE8.integral
    PolarizedE8Basis.volume_basis (by norm_num : (0 : ℝ) < 2) PolarizedE8.minimum ha h0 hr hs he
  rwa [show π * 2 / 2 = π by ring] at ht

theorem leech_limit (h : Test 12 2 1) : Tendsto (rateSequence 12) atTop (𝓝 (2 * π)) := by
  have h4 : Test 12 (√4) 1 := by
    rw [show √4 = 2 by norm_num]
    exact h
  obtain ⟨a, ha, h0, hr, hs, he⟩ := rescale (by norm_num : (0 : ℝ) < 4) h4
  have ht := Chapter20Lattice.limit_of_test PolarizedLeechBasis.basis leech_integral
    PolarizedLeechBasis.volume_basis (by norm_num : (0 : ℝ) < 4) leech_minimum ha h0 hr hs he
  rwa [show π * 4 / 2 = 2 * π by ring] at ht

/-- The limit equalities of 20.1 conditional on the three external Fourier
tests. No theta or capacity bound is assumed. -/
theorem theorem_20_1_of_tests (h1 : Test 1 1 (2 / √3)) (h4 : Test 4 (√2) 1)
    (h12 : Test 12 2 1) :
    Tendsto (rateSequence 1) atTop (𝓝 (π / √3)) ∧
    Tendsto (rateSequence 4) atTop (𝓝 π) ∧
    Tendsto (rateSequence 12) atTop (𝓝 (2 * π)) :=
  ⟨planar_limit h1, e8_limit h4, leech_limit h12⟩

end
end SedenionicHopf.Chapter20SharpRates
