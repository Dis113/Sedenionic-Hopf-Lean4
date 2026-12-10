import SedenionicHopf.HolomorphicRadialGauge
import SedenionicHopf.HolomorphicGauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A controlled homogeneous lift from an actual derivative defect

This is the final quantitative radial step in Lemma 20.3. The potential is
the actual logarithmic squared Hilbert norm minus `π ‖z‖²`; the correcting
holomorphic function is the actual radial integral of the input form `g`.
The resulting homogeneous vector is the explicit exponential gauge.

The input holomorphic approximation `g` and its real derivative-defect
estimate still have to be constructed from the small mixed complex Hessian.
This module does not claim the complete Lemma 20.3, a lift of an arbitrary
projective map, or the preceding integral-to-pointwise estimates.
-/

noncomputable section

namespace SedenionicHopf.ControlledHolomorphicGauge

open Metric
open HolomorphicRadialGauge HolomorphicGauge

variable {V E : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Error of the actual squared Hilbert norm from the flat potential. -/
def potentialError (F : V → E) (z : V) : ℝ :=
  Real.log (‖F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2

/-- The actual exponential gauge obtained by radial integration of `g`. -/
def radialGauge (F : V → E) (g : V → V →L[ℂ] ℂ) : V → E :=
  gauge (potentialError F 0) (radialIntegral g) F

/-- This exponential gauge creates no zeros. -/
theorem radialGauge_ne_zero {F : V → E} (g : V → V →L[ℂ] ℂ) {z : V}
    (h0 : F z ≠ 0) : radialGauge F g z ≠ 0 :=
  gauge_ne_zero (potentialError F 0) (radialIntegral g) h0

/-- The gauge is an equality in the actual projectivization, at every
point at which the original homogeneous vector is nonzero. -/
theorem projectivization_radialGauge {F : V → E} (g : V → V →L[ℂ] ℂ) {z : V}
    (h0 : F z ≠ 0) :
    Projectivization.mk ℂ (radialGauge F g z) (radialGauge_ne_zero g h0) =
      Projectivization.mk ℂ (F z) h0 :=
  projectivization_gauge (potentialError F 0) (radialIntegral g) h0

/-- Exact change of the actual flat-potential error under the radial gauge. -/
theorem potentialError_radialGauge {F : V → E} (g : V → V →L[ℂ] ℂ) {z : V}
    (h0 : F z ≠ 0) :
    potentialError (radialGauge F g) z =
      potentialError F z - potentialError F 0 - 2 * (radialIntegral g z).re := by
  unfold potentialError radialGauge
  rw [log_norm_sq_gauge _ _ h0]
  dsimp only [potentialError]
  ring

section Holomorphic

variable [FiniteDimensional ℂ V]

/-- The explicit gauged vector is holomorphic on the original ball. -/
theorem differentiableOn_radialGauge {R : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) :
    DifferentiableOn ℂ (radialGauge F g) (ball 0 R) :=
  differentiableOn_gauge (potentialError F 0)
    (differentiableOn_radialIntegral_of_analytic hg) hF.differentiableOn

end Holomorphic

section RealPotential

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- The actual potential is real smooth wherever the analytic homogeneous
vector is nonzero. In particular it has the `C¹` regularity needed for
the radial fundamental theorem of calculus. -/
theorem contDiffOn_potentialError {R : ℝ} {F : V → E}
    (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : V) R, F z ≠ 0) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (potentialError F) (ball 0 R) := by
  have hc : ContDiffOn ℝ k F (ball 0 R) :=
    (hF.contDiffOn_of_completeSpace (n := k)).restrict_scalars ℝ
  have hn : ContDiffOn ℝ k (fun z => Real.log (‖F z‖ ^ 2)) (ball 0 R) :=
    (hc.norm_sq ℂ).log (fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 z hz)))
  exact hn.sub (contDiffOn_const.mul (contDiff_norm_sq ℂ).contDiffOn)

/-- Integrating the actual real derivative defect gives a pointwise
logarithmic-norm bound for the explicit gauged homogeneous vector. -/
theorem abs_log_norm_sq_radialGauge_sub_le {R ε : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : V) R, F z ≠ 0)
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hdefect : ∀ x ∈ ball (0 : V) R, ∀ w : V,
      |fderiv ℝ (potentialError F) x w - 2 * (g x w).re| ≤ ε * ‖w‖)
    {z : V} (hz : z ∈ ball 0 R) :
    |Real.log (‖radialGauge F g z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ ε * ‖z‖ := by
  change |potentialError (radialGauge F g) z| ≤ ε * ‖z‖
  rw [potentialError_radialGauge g (h0 z hz)]
  exact abs_sub_re_radialIntegral_le (contDiffOn_potentialError hF h0 1)
    hg.continuousOn hdefect hz

variable [FiniteDimensional ℂ V]

/-- The final controlled-lift construction: the vector is explicitly
obtained from the given homogeneous lift and the radial integral of `g`.
The form `g` and its derivative-defect estimate are inputs here; deriving
them from a small mixed Hessian remains a separate proof obligation. -/
theorem exists_controlled_lift {R ε : ℝ} {F : V → E}
    {g : V → V →L[ℂ] ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : V) R, F z ≠ 0)
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hdefect : ∀ x ∈ ball (0 : V) R, ∀ w : V,
      |fderiv ℝ (potentialError F) x w - 2 * (g x w).re| ≤ ε * ‖w‖) :
    ∃ G : V → E, ∃ hG : ∀ z ∈ ball (0 : V) R, G z ≠ 0,
      DifferentiableOn ℂ G (ball 0 R) ∧
      (∀ z (hz : z ∈ ball (0 : V) R),
        Projectivization.mk ℂ (G z) (hG z hz) = Projectivization.mk ℂ (F z) (h0 z hz)) ∧
      ∀ z ∈ ball (0 : V) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ ε * ‖z‖ := by
  refine ⟨radialGauge F g, (fun z hz => radialGauge_ne_zero g (h0 z hz)),
    differentiableOn_radialGauge hF hg, ?_, ?_⟩
  · intro z hz
    exact projectivization_radialGauge g (h0 z hz)
  · intro z hz
    exact abs_log_norm_sq_radialGauge_sub_le hF h0 hg hdefect hz

end RealPotential
end SedenionicHopf.ControlledHolomorphicGauge
