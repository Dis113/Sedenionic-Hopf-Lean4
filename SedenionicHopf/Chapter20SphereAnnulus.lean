import SedenionicHopf.Chapter20SphereDamping
import SedenionicHopf.SphereReproduce
import SedenionicHopf.SphereAnnulus

/-!
# The cubic-root annular bound in Theorem 20.19

This is the last display before "Returning to the mean deficit" on
page 293 of version 4.17. The normalized piece of the original Fourier
transform is bounded directly. There are no auxiliary tree, packet,
cutoff or projection hypotheses on the input.
-/

namespace SedenionicHopf.Chapter20SphereAnnulus

open MeasureTheory Filter EuclideanWirtinger BargmannInput WindowDecay
  HopfDirections Chapter20HopfDirections OuterProjectionFourier DampPlateau
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n

/-- One constant for all admissible bands, all target dimensions,
and all integrable tests with the prescribed spectrum. -/
theorem bands (hn : 2 ≤ n) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hμ : 0 < μ) (C : ℝ) (p : ℕ) :
    ∃ W : ℝ, 0 < W ∧ ∀ᶠ Q : ℝ in atTop,
    let S := width κ Q
    let R := Real.sqrt (μ * Q + 1)
    let l := 1 + (S^2)⁻¹
    let V := (S^2/2)^n
    ∀ j : ℕ, (j:ℝ) ≤ R^2/2 →
    let r := l*Real.sqrt (R^2-j)
    ∀ {d : ℕ} {G : E → Source d} {Φ : E → ℂ},
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      SliceNeed.part R l V Φ j ≤ W *
        (R^(2*n-2) * (factor R r l * (∫ x, ‖Φ x‖) / V)) ^ (1/3:ℝ) := by
  obtain ⟨χ,K,A,H,D,U,T,J,hi,hnorm,_,_,_,_,hD,_,hT,hJ,hb⟩ :=
    Chapter20SphereDamping.bands hn hB hκ hμ C p
  obtain ⟨L,hL,hχ⟩ := SphereWindow.decay_bound χ (4*n+10)
  rw [show 2*(4*n+10) = Tube.order n by unfold Tube.order; omega] at hχ
  obtain ⟨P,hP,hp⟩ := SphereReproduce.bound n
  let W := T + 2 * (Real.sqrt D * Real.sqrt (P*L*J))
  refine ⟨W+1, by unfold W; positivity, ?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with Q hq hQ
  intro S R l V j hj r d G Φ hg hΦ heq
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (mul_nonneg hμ.le hQ.le))
  have hS : 0 < S := by unfold S width; positivity
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨s,t,hs,hj'⟩ := hq
  obtain ⟨_,_,_,_,_,_,_,_,hθ,_⟩ := hs
  obtain ⟨m,hm,hf⟩ := hj' j hj
  obtain ⟨_,_,_,hsup,_⟩ := hm
  obtain ⟨f,a,_,hN,_,ha,_,_,_,_,hpart,hest,hl⟩ := hf hg hΦ heq
  let θ := fun i : E × ℂ => i.2 • i.1
  have hu : ∀ i ∈ s ×ˢ t, ∀ᵐ x, ‖a i x‖^2 ≤ P * TubeStability.average R (a i) (θ i) x := by
    intro i hmem
    apply hp hR r (θ i) (hθ i hmem) (a i)
    filter_upwards [ha i hmem] with ξ hξ
    intro hx
    apply hsup i hmem ξ
    intro hz
    exact hx (by rw [hξ,hz,Complex.ofReal_zero,zero_mul])
  have hε : 0 ≤ (∫ x, ‖f x‖) / V := div_nonneg (integral_nonneg fun _ => norm_nonneg _) hV.le
  have hfinal := hpart.trans (SphereAnnulus.estimate hR hL hP.le hθ χ.continuous.measurable
    hi hnorm hχ hu hest hl hV hD.le hJ hε)
  rw [← hN]
  exact hfinal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) hε) _))

end
end SedenionicHopf.Chapter20SphereAnnulus
