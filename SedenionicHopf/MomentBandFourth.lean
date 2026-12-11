import SedenionicHopf.MomentBandOverlap

/-!
# Fourth moment of the centered planar packet sum

The actual centered spectrum is continuous and compactly supported.
Apply the sector estimate directly to it. Reproduction on each cap
reduces the remaining square function to the same positive tube
averages that already account for the subtracted Gaussian.
-/

namespace SedenionicHopf.MomentBandFourth

open MeasureTheory Filter EuclideanWirtinger Finset Packet OuterProjectionFourier
  OuterTail MomentBandOverlap
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem combine {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R r W : ℝ} {s : Finset E} {F : E → E → ℂ},
      1 ≤ R → 1/2*R ≤ r → 1+4*M ≤ r → r ≤ 2*R → 0 ≤ W →
      (∀ θ ∈ s, ‖θ‖ = 1) →
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
      (∀ θ ∈ s, Continuous (F θ)) → (∀ θ ∈ s, HasCompactSupport (F θ)) →
      (∀ θ ∈ s, ∀ ξ, F θ ξ ≠ 0 → ξ ∈ cap R r M θ) →
      (∀ θ ∈ s, Integrable (fun x => ‖𝓕⁻ (F θ) x‖^2)) →
      (∀ t : Finset E, t ⊆ s → (∫ x, (∑ θ ∈ t, ‖𝓕⁻ (F θ) x‖^2)^2) ≤ W) →
      Integrable (fun x => ‖∑ θ ∈ s, 𝓕⁻ (F θ) x‖^4) ∧
      (∫ x, ‖∑ θ ∈ s, 𝓕⁻ (F θ) x‖^4) ≤ K * W := by
  obtain ⟨P,hP,hsector⟩ := PacketFourth.sector (by norm_num : (0:ℝ) < 1/2) hM
  obtain ⟨N,hN,hcombine⟩ := PacketSector.combine
  refine ⟨N*(P+1), by positivity, ?_⟩
  intro R r W s F hR hr hr' hru hW hθ hsep hc hk hs hi ht
  let u (θ : E) := 𝓕⁻ (F θ)
  let v (θ x : E) := ‖u θ x‖^2
  have hu (θ : E) (h : θ ∈ s) : AEStronglyMeasurable (u θ) volume := by
    have hf : Integrable (F θ) := (hc θ h).integrable_of_hasCompactSupport (hk θ h)
    have he : u θ = fun x => 𝓕 (F θ) (-x) :=
      funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)
    rw [he]
    exact ((FourierPositive.continuous_transform hf).comp continuous_neg).aestronglyMeasurable
  have hv (θ : E) (h : θ ∈ s) : AEStronglyMeasurable (v θ) volume :=
    (hi θ h).aestronglyMeasurable
  have h : PacketSector.Concl s u v v (N*((P+1)*W)) := by
    refine hcombine s id u v v (by positivity) hθ hu hv hv ?_
    intro t hts hsmall
    obtain ⟨hi₁,hi₂,he⟩ := hsector t id hR hr' hru (fun θ h => hθ θ (hts h))
      (fun θ h φ h' hn => separated hR hr (hsep θ (hts h) φ (hts h') hn))
      hsmall F (fun θ h => hc θ (hts h)) (fun θ h => hk θ (hts h))
      (fun θ h => hs θ (hts h)) (fun θ h => hi θ (hts h))
    have hb := (ht t hts).trans (le_mul_of_one_le_left hW (le_add_of_nonneg_left hP.le))
    exact ⟨hi₁,hi₂,hi₂,he.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (ht t hts) (integral_nonneg fun _ => sq_nonneg _) (by positivity)), hb,hb⟩
  exact ⟨h.1, h.2.2.2.1.trans_eq (mul_assoc _ _ _).symm⟩

/-- In particular this applies after subtracting the Gaussian packets. -/
theorem fourth {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R r W : ℝ} {s : Finset E} {a : E → L²} {F : E → E → ℂ},
      1 ≤ R → 1/2*R ≤ r → 1+4*M ≤ r → r ≤ 2*R → 0 ≤ W →
      (∀ θ ∈ s, ‖θ‖ = 1) →
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
      (∀ θ ∈ s, Continuous (F θ)) → (∀ θ ∈ s, HasCompactSupport (F θ)) →
      (∀ θ ∈ s, ∀ ξ, F θ ξ ≠ 0 → ξ ∈ cap R r M θ) →
      (∀ θ ∈ s, ∀ᵐ ξ, fourier (a θ) ξ = F θ ξ) →
      Integrable (fun x => (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) →
      (∫ x, (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ≤ W →
      Integrable (fun x => ‖∑ θ ∈ s, a θ x‖^4) ∧ (∫ x, ‖∑ θ ∈ s, a θ x‖^4) ≤ K * W := by
  obtain ⟨P,hP,hp⟩ := OuterCap.bound hM
  obtain ⟨K,hK,hk⟩ := combine hM
  refine ⟨K*P^2, by positivity, ?_⟩
  intro R r W s a F hR hr hr' hru hW hθ hsep hc ht hs he hi hw
  have hf (θ : E) (h : θ ∈ s) : Integrable (F θ) :=
    (hc θ h).integrable_of_hasCompactSupport (ht θ h)
  have ha (θ : E) (h : θ ∈ s) := MomentBandOverlap.inverse (hf θ h) (he θ h)
  have h2 (θ : E) (h : θ ∈ s) : Integrable (fun x => ‖𝓕⁻ (F θ) x‖^2) :=
    ((Lp.memLp (a θ)).ae_eq (ha θ h)).norm.integrable_sq
  have hpoint (θ : E) (h : θ ∈ s) (x : E) :
      ‖𝓕⁻ (F θ) x‖^2 ≤ P * tubeEnergy R (a θ) θ x := by
    refine (hp hR r θ (hθ θ h) _ (hf θ h) (hs θ h) x).trans_eq (congrArg (P * ·) ?_)
    apply integral_congr_ae
    filter_upwards [ha θ h] with z hz
    rw [hz]
  have hsub (t : Finset E) (hts : t ⊆ s) :
      (∫ x, (∑ θ ∈ t, ‖𝓕⁻ (F θ) x‖^2)^2) ≤ P^2 * W := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hi.const_mul (P^2)) ?_).trans ?_
    · filter_upwards with x
      rw [← mul_pow]
      refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) ?_ 2
      rw [Finset.mul_sum]
      exact (sum_le_sum (fun θ h => hpoint θ (hts h) x)).trans
        (sum_le_sum_of_subset_of_nonneg hts fun _ _ _ =>
          mul_nonneg hP.le (tube_nonneg hR _ _ _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  obtain ⟨hj,hb⟩ := hk hR hr hr' hru (mul_nonneg (sq_nonneg _) hW) hθ hsep hc ht hs h2 hsub
  have heq : (fun x => ‖∑ θ ∈ s, a θ x‖^4) =ᵐ[volume]
      (fun x => ‖∑ θ ∈ s, 𝓕⁻ (F θ) x‖^4) := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr ha] with x hx
    rw [sum_congr rfl (fun θ h => hx θ h)]
  exact ⟨hj.congr heq.symm, (integral_congr_ae heq).trans_le
    (hb.trans_eq (mul_assoc _ _ _).symm)⟩

end
end SedenionicHopf.MomentBandFourth
