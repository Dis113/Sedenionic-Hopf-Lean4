import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.LocalFourierObstruction

/-!
# The finite-radius comparison for a holomorphic lift on an open ball

The Fourier integral uses a measurable field on the whole vector space.
We first convert the values of the lift to ordinary coordinates and
extend by zero off the ball. The pointwise hypotheses on the ball give the
almost-everywhere hypotheses for the restricted measure and its product.
-/

namespace SedenionicHopf.BallFourierBridge

open Metric MeasureTheory EuclideanWirtinger
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The explicit first-moment inequality on a ball in complex dimension n,
with only local regularity, nonvanishing and overlap assumptions on the lift. -/
theorem quantitative_fourier_obstruction {n d : ℕ} [NeZero n] [NeZero d]
    {a : SchwartzMap (Source n) ℂ} (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    {R T ε : ℝ} (hR : 0 < R) (hT : 0 < T) (hε : 0 ≤ ε)
    {G : Source n → EuclideanSpace ℂ (Fin d)} (hG : DifferentiableOn ℂ G (ball 0 T))
    (h0 : ∀ z ∈ ball 0 T, G z ≠ 0)
    (hOverlap : ∀ z ∈ ball 0 T, ∀ w ∈ ball 0 T, ‖z - w‖ ≤ R →
      (Matrix.trace (ProjectiveProjector.projector (fun j => G z j) *
        ProjectiveProjector.projector (fun j => G w j))).re ≤
          Real.exp (-Real.pi * ‖z - w‖ ^ 2) + ε) :
    (R ^ (2 * n) / (d : ℝ)) *
        ((𝓕 a 0).re - (((2 * n : ℕ) : ℝ) * R / T) * LocalFourierObstruction.firstMoment a) ≤
      (a 0).re * (1 + ε * (R ^ (2 * n) * volume.real (ball (0 : Source n) 1))) := by
  classical
  let e := EuclideanSpace.equiv (Fin d) ℂ
  let F : Source n → Fin d → ℂ := (ball (0 : Source n) T).piecewise (e ∘ G) 0
  have hF : Measurable F :=
    (e.continuous.comp_continuousOn hG.continuousOn).measurable_piecewise
      continuous_zero.continuousOn measurableSet_ball
  have hFe (z : Source n) (hz : z ∈ ball 0 T) : F z = e (G z) :=
    Set.piecewise_eq_of_mem _ _ _ hz
  let μ : Measure (Source n) := LocalFourierObstruction.ballMeasure T
  have hmem : ∀ᵐ z ∂μ, z ∈ ball (0 : Source n) T := ae_restrict_mem measurableSet_ball
  have hFn : ∀ᵐ z ∂μ, F z ≠ 0 := by
    filter_upwards [hmem] with z hz
    rw [hFe z hz, ne_eq, map_eq_zero_iff e e.injective]
    exact h0 z hz
  have hFo : ∀ᵐ p ∂μ.prod μ, ‖p.1 - p.2‖ ≤ R →
      (Matrix.trace (ProjectiveProjector.projector (F p.1) *
        ProjectiveProjector.projector (F p.2))).re ≤
        GaussianOverlap.unitGaussian (p.1 - p.2) + ε := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with p hp hq
    rw [hFe p.1 hp, hFe p.2 hq]
    exact hOverlap _ hp _ hq
  have h := LocalFourierObstruction.quantitative_fourier_obstruction ha haReal haSign
    hR hT hε F hF hFn hFo
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [BallAverages.volume_real_ball_eq (0 : Source n) hR.le, hdim] at h
  exact h

end
end SedenionicHopf.BallFourierBridge
