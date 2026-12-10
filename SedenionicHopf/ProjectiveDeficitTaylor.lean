import SedenionicHopf.AnalyticMetricDeficitChart
import SedenionicHopf.AnalyticMetricDeficitTaylor
import SedenionicHopf.ProjectiveMetric

/-!
# Uniform actual Taylor bounds for the intrinsic projective deficit

All constants are fixed before the target dimension or projective map.
The original local holomorphic and metric hypotheses supply both the
actual real power series and its quantitative remainder.
-/

namespace SedenionicHopf.ProjectiveDeficitTaylor

open Complex Metric Set
open scoped Topology
open UniformProjectiveChart ProjectiveMetric AnalyticMetricDeficit

noncomputable section

/-- A fixed radius for the quantitative real Taylor remainder. -/
def deficitTaylorRadius : ℝ := chartRadius / 8

/-- The actual fixed-order Taylor constant, independent of source and
target dimensions. -/
def deficitTaylorConstant (k : ℕ) : ℝ :=
  2 * chartExtensionBound chartRadius * (chartRadius / 4)⁻¹ ^ k

theorem deficitTaylorRadius_pos : 0 < deficitTaylorRadius :=
  div_pos chartRadius_pos (by norm_num)

theorem deficitTaylorConstant_nonneg (k : ℕ) : 0 ≤ deficitTaylorConstant k := by
  unfold deficitTaylorConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (chartExtensionBound_nonneg _))
    (pow_nonneg (inv_nonneg.mpr (div_nonneg chartRadius_pos.le (by norm_num))) k)

/-- Every actual contractive holomorphic projective map has the same
fixed-radius, fixed-order Taylor remainder bound for its intrinsic
normalized energy deficit. No global lift or Taylor bound is supplied. -/
theorem exists_projectiveDeficit_powerSeries_bound {n d : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ (EuclideanSpace ℂ (Fin d))}
    (hf : ∀ x, HasContractiveMetricAt f x) (x : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    ∃ p : FormalMultilinearSeries ℝ (EuclideanSpace ℂ (Fin n)) ℝ,
      HasFPowerSeriesAt (projectiveDeficit f) p x ∧
      ∀ h : EuclideanSpace ℂ (Fin n), ‖h‖ ≤ deficitTaylorRadius →
        ‖projectiveDeficit f (x + h) - p.partialSum k h‖ ≤
          deficitTaylorConstant k * ‖h‖ ^ k := by
  obtain ⟨p, hp⟩ := analyticAt_projectiveDeficit (hf x).hasHolomorphicLiftAt
  obtain ⟨e, g, he, hg, _hg0, horth, hbound, h0, hrep⟩ := exists_uniform_affine_chart hf x
  have hline : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ ≤ 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (closedBall 0 (chartRadius / 4)) ∧
      (∀ z ∈ sphere (0 : ℂ) (chartRadius / 4), ‖H z‖ ≤ chartExtensionBound chartRadius) ∧
      ∀ t : ℝ, |t| < chartRadius / 4 → H (t : ℂ) = (projectiveDeficit f (x + t • u) : ℂ) := by
    intro u hu
    obtain ⟨H, hH, hB, hreal⟩ := exists_bounded_deficit_line_extension hn chartRadius_pos
      hg he horth hbound u hu
    refine ⟨H, hH, hB, ?_⟩
    intro t ht
    have hmem : x + t • u ∈ ball x chartRadius := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖u‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg t)
        _ < chartRadius := by nlinarith [chartRadius_pos]
    rw [hreal t ht, projectiveDeficit_eq_of_lift isOpen_ball hmem
      ((differentiableOn_const e).add hg) h0 hrep]
  refine ⟨p, hp, ?_⟩
  intro h hh
  apply norm_sub_partialSum_le_of_bounded_line_extensions hp
    (chartExtensionBound_nonneg _) (div_pos chartRadius_pos (by norm_num)) hline k
  change ‖h‖ ≤ chartRadius / 4 / 2
  simpa only [deficitTaylorRadius, div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hh

end
end SedenionicHopf.ProjectiveDeficitTaylor
