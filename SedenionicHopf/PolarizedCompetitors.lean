import SedenionicHopf.Chapter20Lattice

/-!
# Periods of the actual projective competitors in Proposition 20.6

Retain the common automorphy factor through rank-one subtraction.
Projectivizing removes it, and the same dilation rescales the periods
and produces the required contractive metric.
-/

namespace SedenionicHopf.PolarizedCompetitors

open Filter MeasureTheory EuclideanWirtinger PolarizedMultiplier PolarizedKernel
  PolarizedSections PeriodicPotential ProjectiveCapacity UniformProjectiveChart
open scoped Real InnerProductSpace Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
  (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}

theorem automorphic_lift (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {q : ℕ} (hq : 0 < q) (hp : ∀ z, 1 / 2 ≤ normalizedDiagonal n q b B z) :
    ∃ F : Source n → Source (q ^ n), Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
      (∀ z, error q F z = Real.log (normalizedDiagonal n q b B z)) ∧
      ∀ r z, F (z + point b r) = multiplier q b B r z • F z := by
  obtain ⟨G, hG, he, _, ha⟩ := PolarizedDecomposition.automorphic_decomposition hq
    (PolarizedSpan.fundamental_domain b volume).2.2.1
    ((PolarizedTrace.integral_normalizedDiagonal n hq b hB volume).trans hvol)
    (entire_column b hq B) (idempotent b hq hB) hB
  obtain ⟨hF, h0, hlog⟩ := PolarizedDiagonal.normalize hq G hG he hp
  refine ⟨_, hF, h0, hlog, fun r z => ?_⟩
  dsimp only
  rw [ha, smul_comm]

theorem periodic_competitors [NeZero n]
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      let L := (q : ℝ) + C * q ^ 2 * Real.exp (-(π * μ / 2) * q)
      ∃ f : Source n → Projectivization ℂ (Source (q ^ n)),
        (∀ x, HasContractiveMetricAt f x) ∧
        (∀ r, Function.Periodic f (√L • point b r)) ∧
        Tendsto (maximalAverage f) atTop (𝓝 (q / L)) := by
  obtain ⟨M, hM, h⟩ := PolarizedEstimates.eventual_estimates B hμ hmin
  refine ⟨M / π, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with q he hq
  obtain ⟨F, hF, h0, hlog, ha⟩ := automorphic_lift b hB hvol hq he.2.1
  have hc : HasCompactCell (error q F) := by
    rw [funext hlog]
    exact PolarizedCell.compact_log b (normalizedDiagonal_periodic n q hB)
  let L := (q : ℝ) + M / π * q ^ 2 * Real.exp (-(π * μ / 2) * q)
  have hL : 0 < L := by dsimp [L]; positivity
  have hm (x u : Source n) : DirectionalFubiniStudy.directionalMetric F x u ≤ L * ‖u‖ ^ 2 := by
    refine (LogDiagonalBound.directionalMetric_le hF h0 he.1 hlog (he.2.1 x) (he.2.2 x) u).trans_eq ?_
    dsimp only [L]
    ring
  obtain ⟨hf, ht⟩ := PeriodicCapacity.normalized_competitor hF h0 hc hL hm
  refine ⟨_, hf, fun r x => ?_, ht⟩
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨multiplier q b B r ((√L)⁻¹ • x), ?_⟩
  change _ = F ((√L)⁻¹ • (x + √L • point b r))
  rw [smul_add, inv_smul_smul₀ (by positivity : √L ≠ 0), ha]

end
end SedenionicHopf.PolarizedCompetitors
