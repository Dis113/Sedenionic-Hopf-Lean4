import SedenionicHopf.LocalProjectiveLift
import SedenionicHopf.MetricDiscrepancy
import SedenionicHopf.Chapter20NearlyFlatLift

/-!
# Local metric control implies a Gaussian lift in Lemma 20.8

Only the outer ball needs local holomorphic representatives. On the
intermediate polydisk the directional error can have either sign.
-/

namespace SedenionicHopf.LocalMetricGauge

open Metric Set
open EuclideanWirtinger ProjectiveHolomorphic ProjectiveMetric ProjectedCovector
  Chapter20CauchyGauge Chapter20NearlyFlatLift MetricDiscrepancy

noncomputable section

/-- Construct a nonvanishing holomorphic representative and bound both
its potential error and the original Hilbert--Schmidt discrepancy. -/
theorem controlled_lift {n d : ℕ} [NeZero n] {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x ∈ ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * T), HasHolomorphicLiftAt f x)
    (h : ∀ x ∈ euclideanClosedPolydisk n (2 * T), ∀ v : Source n, ‖v‖ ≤ 1 →
      |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ ε) :
    HasGaussianLift f T (32 * Real.pi * ((2 : ℝ) ^ n - 1) * T ^ 2 * ε) ∧
      ∀ x ∈ ball (0 : Source n) T, hs f x ≤ 4 * (n : ℝ) * ε := by
  obtain ⟨U, hU, hpoly, F, hF, h0, hrep⟩ := LocalProjectiveLift.exists_lift hT hf
  have hη : 0 ≤ 4 * Real.pi * ε := by positivity
  obtain ⟨G, hG0, hG, hGrep, hbound⟩ :=
    exists_controlled_lift_of_mixed_hessian n hU hF h0 hT hpoly hη
      (fun x hx => norm_mixedHessian_le hU hF h0 hrep (hpoly hx) hε (h x hx))
  refine ⟨⟨G, hG, hG0, ?_, ?_⟩, ?_⟩
  · intro z hz
    exact (hGrep z hz).trans (hrep z (ball_subset_domain n hT hpoly hz))
  · intro z hz
    exact (hbound z hz).trans_eq (by ring)
  · intro z hz
    have hz' : z ∈ euclideanClosedPolydisk n (2 * T) :=
      ball_subset_domain n hT (Subset.refl _) hz
    exact hs_le_of_directional
      ⟨U, hU, hpoly hz', F, hF.differentiableOn, h0, hrep⟩ hε (h z hz')

end
end SedenionicHopf.LocalMetricGauge
