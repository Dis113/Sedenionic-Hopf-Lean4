import SedenionicHopf.PolarizedRate
import SedenionicHopf.PolarizedSections

/-!
# The general lattice inequality of Proposition 20.6

The hypotheses describe a real lattice basis, an integral imaginary Gram
matrix, a unit fundamental cell and a positive lower bound on the squared
length of nonzero vectors. The analytic and dimensional properties of the
theta sections have all been proved. The exact shortest length is attained.
-/

namespace SedenionicHopf.Chapter20Lattice

open Filter MeasureTheory EuclideanWirtinger ProjectiveCapacity
  PolarizedMultiplier PolarizedSpan ExponentialAbsorption
open scoped InnerProductSpace Real Topology FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ} [NeZero n]
  (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}

/-- The lattice capacity estimate for every positive target dimension.
Any lower bound on the squared minimum may be used. -/
theorem lattice_gap (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-(π * μ / 2) * q) :=
  PolarizedRate.gap_of_decomposition b hB hvol hμ hmin
    (PolarizedSections.decomposition b hB hvol)

theorem lattice_liminf (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    π * μ / 2 ≤ liminf (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop :=
  PolarizedRate.liminf_of_decomposition b hB hvol hμ hmin
    (PolarizedSections.decomposition b hB hvol)

/-- The actual squared minimum is attained and gives both estimates. -/
theorem proposition_20_6_lattice (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) :
    ∃ r : ι → ℤ, r ≠ 0 ∧ let μ := ‖point b r‖ ^ 2
      0 < μ ∧ (∀ s, s ≠ 0 → μ ≤ ‖point b s‖ ^ 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
        1 - capacity n d ≤ C * q * Real.exp (-(π * μ / 2) * q)) ∧
      π * μ / 2 ≤ liminf (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop := by
  obtain ⟨r, hr, hp, hm⟩ := exists_minimum b
  exact ⟨r, hr, hp, hm, lattice_gap b hB hvol hp hm, lattice_liminf b hB hvol hp hm⟩

/-- Matching the lattice exponent with a Fourier test suffices for the limit. -/
theorem limit_of_test (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    {a : SchwartzMap (Source n) ℂ} (ha : FourierPositive.HasNonnegativeFourier a)
    (h0 : 0 < (𝓕 a 0).re) (haReal : ∀ x, (a x).im = 0)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (he : FourierTestMargin.exponent a = π * μ / 2) :
    Tendsto (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop
      (𝓝 (π * μ / 2)) := by
  obtain ⟨C, hC, h⟩ := lattice_gap b hB hvol hμ hmin
  have ht := SharpRateReduction.limit_of_lattice_bound ha h0 haReal haSign hC
  rw [he] at ht
  exact ht ((eventually_gt_atTop 0).mono h)

end
end SedenionicHopf.Chapter20Lattice
