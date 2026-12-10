import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# The actual boundary Cauchy projection

The operator is defined by a contour integral, and its analyticity follows
from the power series of that integral. The input need only be integrable
on the circle. The norm estimate and reproduction theorem are consequences
of the same literal operator.

This file does not assert a Cauchy--Pompeiu estimate for `f - projection R f`.
-/

namespace SedenionicHopf.CauchyProjection

open Metric Set
open scoped Real Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Boundary Cauchy projection on the circle of radius `R` centered at zero. -/
def projection (R : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ - z)⁻¹ • f ζ

/-- The exact power series of the boundary integral, without any holomorphy
assumption on the input. -/
theorem hasFPowerSeriesOnBall_projection [CompleteSpace E] {R : ℝ≥0}
    {f : ℂ → E} (hR : 0 < R) (hf : CircleIntegrable f 0 R) :
    HasFPowerSeriesOnBall (projection R f) (cauchyPowerSeries f 0 R) 0 R :=
  hasFPowerSeriesOn_cauchy_integral hf hR

theorem analyticOnNhd_projection [CompleteSpace E] {R : ℝ} {f : ℂ → E}
    (hR : 0 < R) (hf : CircleIntegrable f 0 R) :
    AnalyticOnNhd ℂ (projection R f) (ball 0 R) := by
  lift R to ℝ≥0 using hR.le
  have hR' : 0 < R := by exact_mod_cast hR
  simpa only [Metric.emetric_ball_nnreal] using
    (hasFPowerSeriesOnBall_projection hR' hf).analyticOnNhd

theorem differentiableOn_projection [CompleteSpace E] {R : ℝ} {f : ℂ → E}
    (hR : 0 < R) (hf : CircleIntegrable f 0 R) :
    DifferentiableOn ℂ (projection R f) (ball 0 R) :=
  (analyticOnNhd_projection hR hf).differentiableOn

theorem analyticOnNhd_projection_of_continuousOn [CompleteSpace E]
    {R : ℝ} {f : ℂ → E} (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R)) :
    AnalyticOnNhd ℂ (projection R f) (ball 0 R) :=
  analyticOnNhd_projection hR (hf.circleIntegrable hR.le)

theorem differentiableOn_projection_of_continuousOn [CompleteSpace E]
    {R : ℝ} {f : ℂ → E} (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R)) :
    DifferentiableOn ℂ (projection R f) (ball 0 R) :=
  (analyticOnNhd_projection_of_continuousOn hR hf).differentiableOn

/-- A boundary bound controls the projection on every strictly smaller disk.
The estimate does not introduce a factor depending on the target dimension. -/
theorem norm_projection_le {R r M : ℝ} {f : ℂ → E} {z : ℂ}
    (hrR : r < R) (hz : ‖z‖ ≤ r) (hBound : ∀ ζ ∈ sphere (0 : ℂ) R, ‖f ζ‖ ≤ M) :
    ‖projection R f z‖ ≤ R / (R - r) * M := by
  have hR : 0 ≤ R := (norm_nonneg z).trans (hz.trans hrR.le)
  have hden : 0 < R - r := sub_pos.mpr hrR
  have hkernel : ∀ ζ ∈ sphere (0 : ℂ) R, ‖(ζ - z)⁻¹ • f ζ‖ ≤ M / (R - r) := by
    intro ζ hζ
    have hζnorm : ‖ζ‖ = R := by simpa only [mem_sphere, dist_zero_right] using hζ
    have hlower : R - r ≤ ‖ζ - z‖ := by
      have h := norm_sub_norm_le ζ z
      rw [hζnorm] at h
      linarith
    have hζz : 0 < ‖ζ - z‖ := hden.trans_le hlower
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    apply (div_le_div_iff₀ hζz hden).2
    calc
      ‖f ζ‖ * (R - r) ≤ M * (R - r) :=
        mul_le_mul_of_nonneg_right (hBound ζ hζ) hden.le
      _ ≤ M * ‖ζ - z‖ :=
        mul_le_mul_of_nonneg_left hlower ((norm_nonneg (f ζ)).trans (hBound ζ hζ))
  calc
    ‖projection R f z‖ ≤ R * (M / (R - r)) :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hkernel
    _ = R / (R - r) * M := by ring

/-- The bound used when each Cauchy projection is taken on radius `2 * R`
and evaluated at coordinate distance at most `R`. -/
theorem norm_projection_two_mul_le {R M : ℝ} {f : ℂ → E} {z : ℂ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R)
    (hBound : ∀ ζ ∈ sphere (0 : ℂ) (2 * R), ‖f ζ‖ ≤ M) :
    ‖projection (2 * R) f z‖ ≤ 2 * M := by
  have h := norm_projection_le (by linarith : R < 2 * R) hz hBound
  have heq : 2 * R / (2 * R - R) * M = 2 * M := by
    have hR0 : R ≠ 0 := ne_of_gt hR
    rw [show 2 * R - R = R by ring]
    field_simp [hR0]
  simpa only [heq] using h

/-- Cauchy's formula reproduces an actual holomorphic input which is
continuous on the closed disk. -/
theorem projection_eq [CompleteSpace E] {R : ℝ} {f : ℂ → E} {z : ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hz : z ∈ ball 0 R) :
    projection R f z = f z :=
  hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz

theorem projection_eq_of_differentiableOn [CompleteSpace E]
    {R : ℝ} {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hz : z ∈ ball 0 R) :
    projection R f z = f z :=
  projection_eq ((hf.mono closure_ball_subset_closedBall).diffContOnCl) hz

end
end SedenionicHopf.CauchyProjection
