import SedenionicHopf.KissingBoxes
import SedenionicHopf.KissingSlope
import SedenionicHopf.LatticeShift
import SedenionicHopf.FourierScaling
import SedenionicHopf.BargmannInput

/-!
# From a sharp Fourier test to the kissing number

Cell averaging and the finite-box comparison give the required
one-sided lattice inequality for each dilation of the test.
-/

namespace SedenionicHopf.LatticeKissing

open Filter MeasureTheory EuclideanWirtinger FourierPositive FourierScaling
  PolarizedMultiplier ShellScales
open scoped Topology FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} {a : SchwartzMap (Source n) ℂ}
  {r : ℝ → ℝ} {μ : ℝ}

/-- A finite upper bound for the Fourier transform at zero. -/
theorem finite (ha : HasNonnegativeFourier a) (b : Basis ι ℝ (Source n))
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) (F : Finset (ι → ℤ))
    (hs : ∀ i, i ∉ F → (a (point b i)).re ≤ 0) :
    (𝓕 a 0).re ≤ ∑ i ∈ F, (a (point b i)).re :=
  KissingBoxes.finite_bound _ (fun i => (a (point b i)).re) (LatticeShift.cell_sum a b)
    (LatticeShift.integrated ha b hvol) F hs

theorem length_eq [NeZero n] (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (hμ : 0 < μ) (hsharp : (a 0).re = μ ^ n * (𝓕 a 0).re) : squaredLength a = μ := by
  apply (pow_left_inj₀ (length_pos ha h0).le hμ.le (NeZero.ne n)).mp
  exact mul_right_cancel₀ h0.ne' ((ShellScales.length_eq ha h0).trans hsharp)

theorem kissing33 [NeZero n] (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (hrad : ∀ x, (a x).re = r ‖x‖)
    (hμ : 0 < μ) (hsharp : (a 0).re = μ ^ n * (𝓕 a 0).re)
    (b : Basis ι ℝ (Source n)) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    (s : Finset (ι → ℤ)) (hmin : ∀ i, i ≠ 0 → μ ≤ ‖point b i‖ ^ 2)
    (hs : ∀ i, i ∈ s ↔ ‖point b i‖ ^ 2 = μ) :
    r 1 = 0 ∧ (s.card : ℝ) * deriv r 1 = -(2 * n * r 0) ∧ deriv r 1 < 0 ∧
      2 * n * r 0 / (-deriv r 1) = s.card := by
  refine KissingSlope.lattice ha h0 hsign hrad hμ b s ?_ ?_ ?_
  · exact fun i hi => (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hmin i hi⟩
  · intro i
    rw [hs]
    constructor
    · intro h
      refine ⟨?_, by rw [← h, Real.sqrt_sq (norm_nonneg _)]⟩
      rintro rfl
      rw [(PolarizedSpan.point_eq_zero b 0).mpr rfl, norm_zero, zero_pow (by decide)] at h
      exact hμ.ne h
    · rintro ⟨_, h⟩
      rw [h, Real.sq_sqrt hμ.le]
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  change 0 < t at ht
  intro F hF
  let p := Real.sqrt μ / t
  have hp : 0 < p := by unfold p; positivity
  have he (i) : (dilate a p hp (point b i)).re = r (t * ‖point b i‖ / Real.sqrt μ) := by
    rw [dilate_apply, hrad, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 1
    unfold p
    field_simp
  have h := finite (dilate_hasNonnegativeFourier ha p hp) b hvol F
    (fun i hi => by rw [he]; exact hF i hi)
  simp only [he, fourier_dilate_zero, Complex.smul_re, smul_eq_mul, BargmannInput.dim] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le (2*n)))
  have ht' : t * p = Real.sqrt μ := by unfold p; field_simp
  rw [← mul_assoc, ← mul_pow, ht', pow_mul, Real.sq_sqrt hμ.le, ← hsharp, hrad, norm_zero]

end
end SedenionicHopf.LatticeKissing
