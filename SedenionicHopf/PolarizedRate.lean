import SedenionicHopf.PolarizedTrace
import SedenionicHopf.PolarizedEstimates
import SedenionicHopf.PolarizedDiagonal
import SedenionicHopf.PeriodicCapacity

/-!
# From kernel decompositions to the lattice capacity bound of Proposition 20.6

Unit covolume fixes the integral of the normalized diagonal. The uniform
Hessian estimate then supplies the metric bound required for the periodic
competitors. A finite adjustment gives a single constant for every positive
target dimension, including the degrees before the positivity threshold.
-/

namespace SedenionicHopf.PolarizedRate

open MeasureTheory Filter EuclideanWirtinger PolarizedMultiplier PolarizedDiagonal
  ProjectiveCapacity PeriodicCapacity ExponentialAbsorption
open scoped InnerProductSpace Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem sections_of_decomposition (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    (hd : ∀ q : ℕ, 0 < q → HasDecomposition q b B (ZSpan.fundamentalDomain b)) :
    ∃ C : ℝ, 0 < C ∧ LatticeSections n (π * μ / 2) C := by
  obtain ⟨M, hM, he⟩ := PolarizedEstimates.eventual_estimates B hμ hmin
  refine ⟨M / π, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with q hq hq0
  have ht := (PolarizedTrace.integral_normalizedDiagonal n hq0 b hB volume).trans hvol
  obtain ⟨F, hF, h0, hc, hl⟩ := sections_of_estimates hq0 hB ht (hd q hq0) hq.1 hq.2.1 hq.2.2
  refine ⟨F, hF, h0, hc, fun x u => (hl x u).trans_eq ?_⟩
  ring

omit [NeZero n] in
private theorem extend_gap {A C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-A * q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 0 < d → let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ K * q * Real.exp (-A * q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let q (d : ℕ) : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
  let ratio (d : ℕ) := (1 - capacity n d) / (q d * Real.exp (-A * q d))
  obtain ⟨K, hK⟩ := ((Set.finite_lt_nat N).image ratio).bddAbove
  refine ⟨max C K, hC.trans_le (le_max_left _ _), fun d hd => ?_⟩
  have hscale : 1 ≤ dimensionScale n d :=
    Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
  have hp : 0 < q d := Nat.cast_pos.mpr (Nat.floor_pos.mpr hscale)
  change 1 - capacity n d ≤ max C K * q d * Real.exp (-A * q d)
  by_cases h : N ≤ d
  · exact (hN d h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) (Real.exp_pos _).le)
  · have hk : ratio d ≤ max C K :=
      (hK (Set.mem_image_of_mem ratio (show d ∈ {d : ℕ | d < N} from lt_of_not_ge h))).trans
        (le_max_right _ _)
    rw [mul_assoc (max C K)]
    exact (div_le_iff₀ (mul_pos hp (Real.exp_pos _))).mp hk

/-- Uniform estimate for every positive dimension, with an enlarged constant. -/
theorem gap_of_decomposition (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    (hd : ∀ q : ℕ, 0 < q → HasDecomposition q b B (ZSpan.fundamentalDomain b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-(π * μ / 2) * q) := by
  obtain ⟨C, hC, hs⟩ := sections_of_decomposition b hB hvol hμ hmin hd
  exact extend_gap hC (gap_of_sections hC hs)

/-- The lower exponential rate is half π times the squared minimum. -/
theorem liminf_of_decomposition (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    (hd : ∀ q : ℕ, 0 < q → HasDecomposition q b B (ZSpan.fundamentalDomain b)) :
    π * μ / 2 ≤ liminf (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop := by
  obtain ⟨C, hC, hs⟩ := sections_of_decomposition b hB hvol hμ hmin hd
  exact rate_of_sections hC hs

end
end SedenionicHopf.PolarizedRate
