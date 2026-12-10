import SedenionicHopf.WirtingerCovector

/-!
# A controlled gauge from approximation of the actual complex covector

The approximating field is required to be complex `C¹`, which is the
regularity supplied by the iterated boundary Cauchy construction. The
input bound is an operator-norm approximation to the actual Wirtinger
covector of the logarithmic squared norm, not an assumed output gauge.
-/

namespace SedenionicHopf.ControlledCovectorGauge

open Metric
open HolomorphicGauge HolomorphicRadialGauge ControlledHolomorphicGauge
open WirtingerCovector

noncomputable section

variable {V E : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex `C¹` regularity of the approximating covector is enough to
make the explicit radial gauge holomorphic. -/
theorem differentiableOn_radialGauge {R : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : DifferentiableOn ℂ F (ball 0 R))
    (hg : ContDiffOn ℂ 1 g (ball 0 R)) :
    DifferentiableOn ℂ (radialGauge F g) (ball 0 R) :=
  differentiableOn_gauge (potentialError F 0)
    (differentiableOn_radialIntegral hg) hF

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

omit [FiniteDimensional ℂ V] in
/-- Approximate the actual complex covector in operator norm by `M`.
The resulting logarithmic-norm error is explicitly bounded by `2M ‖z‖`. -/
theorem abs_log_norm_sq_radialGauge_sub_le {R M : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : V) R, F z ≠ 0)
    (hg : ContDiffOn ℂ 1 g (ball 0 R))
    (happrox : ∀ x ∈ ball (0 : V) R, ‖covector (potentialError F) x - g x‖ ≤ M)
    {z : V} (hz : z ∈ ball 0 R) :
    |Real.log (‖radialGauge F g z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ (2 * M) * ‖z‖ := by
  change |potentialError (radialGauge F g) z| ≤ (2 * M) * ‖z‖
  rw [potentialError_radialGauge g (h0 z hz)]
  exact abs_sub_re_radialIntegral_le (contDiffOn_potentialError hF h0 1)
    hg.continuousOn
    (fun x hx w => abs_fderiv_sub_two_re_le (happrox x hx) w) hz

/-- The actual explicit homogeneous lift, its projective equality and its
quantitative norm estimate, from a complex `C¹` approximation to the
actual covector. The finite Cauchy construction supplies such a field. -/
theorem exists_controlled_lift {R M : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : V) R, F z ≠ 0)
    (hg : ContDiffOn ℂ 1 g (ball 0 R))
    (happrox : ∀ x ∈ ball (0 : V) R, ‖covector (potentialError F) x - g x‖ ≤ M) :
    ∃ G : V → E, ∃ hG : ∀ z ∈ ball (0 : V) R, G z ≠ 0,
      DifferentiableOn ℂ G (ball 0 R) ∧
      (∀ z (hz : z ∈ ball (0 : V) R),
        Projectivization.mk ℂ (G z) (hG z hz) = Projectivization.mk ℂ (F z) (h0 z hz)) ∧
      ∀ z ∈ ball (0 : V) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ (2 * M) * ‖z‖ := by
  refine ⟨radialGauge F g, (fun z hz => radialGauge_ne_zero g (h0 z hz)),
    differentiableOn_radialGauge hF.differentiableOn hg, ?_, ?_⟩
  · intro z hz
    exact projectivization_radialGauge g (h0 z hz)
  · intro z hz
    exact abs_log_norm_sq_radialGauge_sub_le hF h0 hg happrox hz

end
end SedenionicHopf.ControlledCovectorGauge
