import SedenionicHopf.DampBand
import SedenionicHopf.SphereGroups

/-!
# The actual planar packet sum for Corollary 20.20

Use a continuous representative of each compact spectrum for the
fourth moment and finite cap multiplicity for the second moment.
-/

namespace SedenionicHopf.MomentBandOverlap

open MeasureTheory Metric Filter EuclideanWirtinger Finset Packet OuterProjectionFourier
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private SphereGroups.integrable_block SphereGroups.integral_block
  SphereGroups.integral_sq SphereGroups.active_bound from SedenionicHopf.SphereGroups

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {R r M : ℝ}

theorem separated (hR : 1 ≤ R) (hr : 1/2*R ≤ r) {θ φ : E}
    (h : 1/R ≤ ‖θ-φ‖) : 1/2 ≤ ‖r • θ - r • φ‖ := by
  have hp := zero_lt_one.trans_le hR
  have hr' : 0 ≤ r := by linarith
  rw [← smul_sub,norm_smul_of_nonneg hr']
  exact le_trans (le_of_eq (show (1:ℝ)/2 = 1/2 * R * (1/R) by field_simp))
    (mul_le_mul hr h (by positivity) hr')

theorem square (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 < N ∧ ∀ {R r : ℝ} {s : Finset E} {a : E → L²},
      1 ≤ R → 1/2*R ≤ r → r ≤ 2*R →
      (∀ θ ∈ s, ‖θ‖ = 1) →
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
      (∀ θ ∈ s, ∀ᵐ ξ, fourier (a θ) ξ ≠ 0 → ξ ∈ cap R r M θ) →
      Integrable (fun x => ‖∑ θ ∈ s, a θ x‖^2) ∧
      (∫ x, ‖∑ θ ∈ s, a θ x‖^2) ≤ N * ∑ θ ∈ s, ∫ x, ‖a θ x‖^2 := by
  obtain ⟨N,hN,hpack⟩ := PacketPacking.bound (show (0:ℝ) < 1/2 by norm_num) (2*M)
  refine ⟨N,hN,?_⟩
  intro R r s a hR hr hr' hθ hsep hcap
  have hn := hpack s (fun θ => r • θ)
    (fun θ hi φ hj hne => separated hR hr (hsep θ hi φ hj hne))
  have hi (θ : E) (_ : θ ∈ s) : Integrable (fun ξ => ‖fourier (a θ) ξ‖^2) :=
    (Lp.memLp _).norm.integrable_sq
  refine ⟨SphereGroups.integrable_block s a,?_⟩
  rw [SphereGroups.integral_block, ← fourier.norm_map (∑ θ ∈ s, a θ), map_sum,
    ← SphereGroups.integral_block s (fun θ => fourier (a θ))]
  refine (integral_mono_ae (SphereGroups.integrable_block s (fun θ => fourier (a θ)))
    ((integrable_finset_sum s hi).const_mul N) ?_).trans_eq ?_
  · filter_upwards [(ae_ball_iff s.countable_toSet).mpr hcap] with ξ hξ
    refine SphereGroups.active_bound s (fun θ => fourier (a θ) ξ)
      ((Nat.cast_le.mpr (card_le_card ?_)).trans (hn ξ))
    intro θ h
    obtain ⟨ht,hne⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨ht,?_⟩
    rw [norm_sub_rev]
    exact (PacketPairGeometry.cap_bounds hM hR (by linarith : 0 ≤ r) hr'
      (hθ θ ht) (hξ θ ht hne)).1
  · rw [integral_const_mul, integral_finset_sum s hi]
    simp_rw [SphereGroups.integral_sq, fourier.norm_map]

/-- Transfer a continuous representative of the spectrum back to the packet. -/
theorem inverse {a : L²} {F : E → ℂ} (hi : Integrable F)
    (he : ∀ᵐ ξ, fourier a ξ = F ξ) :
    ⇑a =ᵐ[volume] 𝓕⁻ F := by
  have ha := OuterCapPacket.inverse_ae (hi.congr (EventuallyEq.symm he))
  rw [fourier.symm_apply_apply] at ha
  filter_upwards [ha] with x hx
  rw [hx,Real.fourierIntegralInv_eq,Real.fourierIntegralInv_eq]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [hξ]

end
end SedenionicHopf.MomentBandOverlap
