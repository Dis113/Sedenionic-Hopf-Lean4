import SedenionicHopf.Chapter20CauchyGauge
import SedenionicHopf.HermitianTraceBound

/-!
# A controlled lift from an actual pointwise projective metric deficit

The input homogeneous lift is analytic and nonzero on a neighborhood of
the required closed polydisk. Contractivity and the normalized actual
trace deficit imply the mixed-Hessian estimate, which is then processed
by the explicit Cauchy and radial gauge. The constant depends only on the
source dimension, not on the dimension of the Hilbert target.
-/

namespace SedenionicHopf.Chapter20PointwiseGauge

open Complex Metric Set
open EuclideanWirtinger ProjectedCovector Chapter20CauchyGauge
open HermitianTraceBound

noncomputable section

/-- An explicit source-dimensional constant for the pointwise gauge estimate. -/
def gaugeConstant (n : ℕ) : ℝ :=
  16 * Real.pi * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1)

theorem gaugeConstant_nonneg (n : ℕ) : 0 ≤ gaugeConstant n := by
  have hp : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold gaugeConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Pointwise contractivity and the actual normalized trace deficit give
the uniform logarithmic-norm estimate for the explicit constructed gauge. -/
theorem abs_log_norm_sq_cauchyGauge_sub_le_of_pointwise_deficit
    (n : ℕ) [NeZero n] {U : Set (Source n)} (hU : IsOpen U)
    {F : Source n → E} (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ x ∈ U, F x ≠ 0)
    {R ε : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U)
    (hε : 0 ≤ ε)
    (hcontract : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ u : Source n,
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2)
    (hdeficit : ∀ x ∈ euclideanClosedPolydisk n (2 * R), 1 - energyDensity F x ≤ ε)
    {z : Source n} (hz : z ∈ ball 0 R) :
    |Real.log (‖cauchyGauge n R F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤
      gaugeConstant n * R ^ 2 * ε := by
  have hη : 0 ≤ 2 * Real.pi * (n : ℝ) ^ 2 * ε := by positivity
  have hH : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ j : Fin n, ∀ w : Source n,
      ‖MixedComplexHessian.mixedHessian (ControlledHolomorphicGauge.potentialError F) x
        (EuclideanSpace.single j (1 : ℂ)) w‖ ≤
        (2 * Real.pi * (n : ℝ) ^ 2 * ε) * ‖w‖ := by
    intro x hx j w
    exact norm_mixedHessian_coordinate_le_of_energy_deficit
      hU hF h0 (hpoly hx) (hcontract x hx) (hdeficit x hx) j w
  have h := abs_log_norm_sq_cauchyGauge_sub_le n hU hF h0 hR hpoly hη hH hz
  convert h using 1
  unfold gaugeConstant
  ring

/-- The quantitative controlled-lift conclusion from an actual pointwise
metric deficit. The lift and all auxiliary holomorphic fields are
constructed; only the initial analytic homogeneous lift is supplied. -/
theorem exists_controlled_lift_of_pointwise_deficit
    (n : ℕ) [NeZero n] {U : Set (Source n)} (hU : IsOpen U)
    {F : Source n → E} (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ x ∈ U, F x ≠ 0)
    {R ε : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U)
    (hε : 0 ≤ ε)
    (hcontract : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ u : Source n,
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2)
    (hdeficit : ∀ x ∈ euclideanClosedPolydisk n (2 * R), 1 - energyDensity F x ≤ ε) :
    ∃ G : Source n → E, ∃ hG : ∀ z ∈ ball (0 : Source n) R, G z ≠ 0,
      DifferentiableOn ℂ G (ball 0 R) ∧
      (∀ z (hz : z ∈ ball (0 : Source n) R),
        Projectivization.mk ℂ (G z) (hG z hz) =
          Projectivization.mk ℂ (F z) (h0 z (ball_subset_domain n hR hpoly hz))) ∧
      ∀ z ∈ ball (0 : Source n) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ gaugeConstant n * R ^ 2 * ε := by
  refine ⟨cauchyGauge n R F,
    (fun z hz => cauchyGauge_ne_zero R (h0 z (ball_subset_domain n hR hpoly hz))),
    differentiableOn_cauchyGauge n hU hF h0 hR hpoly, ?_, ?_⟩
  · intro z hz
    exact projectivization_cauchyGauge R (h0 z (ball_subset_domain n hR hpoly hz))
  · intro z hz
    exact abs_log_norm_sq_cauchyGauge_sub_le_of_pointwise_deficit
      n hU hF h0 hR hpoly hε hcontract hdeficit hz

end
end SedenionicHopf.Chapter20PointwiseGauge
