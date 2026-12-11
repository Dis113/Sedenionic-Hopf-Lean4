import SedenionicHopf.MomentBandFourth
import SedenionicHopf.MomentSmall
import SedenionicHopf.MomentMiddle
import SedenionicHopf.MomentPower

/-!
# A common cap estimate for the first two ranges of Corollary 20.20
-/

namespace SedenionicHopf.MomentBandPair

open MeasureTheory Metric Filter EuclideanWirtinger OuterProjectionFourier
  OuterTail Chapter20Directional Packet MomentPower
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Use the same packets and energy budgets throughout. At p = 4/3
we pass to the direct pairing with the better logarithmic exponent. -/
theorem annular {M D : ℝ} (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R r V p : ℝ},
      1 ≤ R → 1/2*R ≤ r → 1+4*M ≤ r → r ≤ 2*R → 0 < V → 1 ≤ p → p ≤ 2 →
      ∀ (s : Finset E) (a : E → L²) (f : L²) (m : E → E → ℝ) (S : Set E),
      MeasurableSet S → Integrable (fun x => ‖f x‖^p) →
      ∀ (q : E → ℂ), Continuous q → (∀ᵐ ξ, fourier f ξ = q ξ) →
      (∀ θ ∈ s, Continuous (m θ)) → (∀ θ ∈ s, ∀ ξ, 0 ≤ m θ ξ) →
      (∀ θ ∈ s, ∀ ξ, m θ ξ ≠ 0 → ξ ∈ cap R r M θ) →
      (∀ θ ∈ s, ∀ᵐ ξ, fourier (a θ) ξ = (m θ ξ : ℂ) * fourier f ξ) →
      (∀ ξ ∈ S, 1 ≤ ∑ θ ∈ s, m θ ξ) →
      (∀ θ ∈ s, ‖θ‖ = 1) →
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
      (∀ θ ∈ s, ∀ᵐ ξ, fourier (a θ) ξ ≠ 0 → ξ ∈ cap R r M θ) →
      (∑ θ ∈ s, ∫ x, ‖a θ x‖^2) ≤ D*V →
      Integrable (fun x => (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) →
      (∫ x, (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ≤ D*V*Real.log (2*R) →
      (∑ θ ∈ s, ∫ ξ in {ξ | r - (M+2)/R ≤ ⟪ξ,θ⟫}, ‖fourier f ξ‖^2) ≤ D*V →
      (∫ ξ in S, ‖fourier f ξ‖^2) / V ≤
        K * (Real.log (2*R) ^ loss p * eta V p f) ^ alpha p := by
  obtain ⟨C,hC,hc⟩ := MomentSmall.annular zero_lt_one (by norm_num : (0:ℝ) < 1/2) hM hD
  obtain ⟨N,hN,hsq⟩ := MomentBandOverlap.square hM
  obtain ⟨U,hU,hfour⟩ := MomentBandFourth.fourth hM
  let B := max (N*D) (U*D)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max C (1+2*B), by positivity, ?_⟩
  intro R r V p hR hr hr' hru hV hp hp' s a f m S hS hf q hq he hm hn hs hspec hcov
    hθ hsep hcap ha hi hw hd
  have hL : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have he' : 0 ≤ eta V p f :=
    mul_nonneg (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg (integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _)
  have hm0 : ∀ θ ∈ s, ∀ᵐ ξ, 0 ≤ m θ ξ := fun θ h => Eventually.of_forall (hn θ h)
  by_cases hl : p < 4/3
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h := hc hR hr hru hV hp hl.le s id a f m S hS hf hm0 hspec
      (Eventually.of_forall hcov) hθ hsep hcap ha hi hw hd
    rw [Real.mul_rpow (by positivity) he', ← Real.rpow_mul hL.le, small hp hl,
      alpha, if_pos hl, ← mul_assoc]
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let F := fun θ ξ => (m θ ξ : ℂ) * q ξ
  have hF (θ : E) (h : θ ∈ s) : Continuous (F θ) :=
    (Complex.continuous_ofReal.comp (hm θ h)).mul hq
  have hsup (θ : E) (h : θ ∈ s) (ξ) (hnz : F θ ξ ≠ 0) : ξ ∈ cap R r M θ := by
    apply hs θ h ξ
    intro hz
    exact hnz (by simp only [F,hz,Complex.ofReal_zero,zero_mul])
  have hk (θ : E) (h : θ ∈ s) : HasCompactSupport (F θ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (r • θ) (2*M))
    intro ξ hξ
    refine Classical.byContradiction fun hnz => hξ ?_
    rw [mem_closedBall, dist_eq_norm]
    exact (PacketPairGeometry.cap_bounds hM hR (by linarith : 0 ≤ r) hru (hθ θ h)
      (hsup θ h ξ hnz)).1
  have ha' (θ : E) (h : θ ∈ s) : ∀ᵐ ξ, fourier (a θ) ξ = F θ ξ := by
    filter_upwards [hspec θ h, he] with ξ hξ heq
    rw [hξ,heq]
  obtain ⟨h₂,h₂'⟩ := hsq hR hr hru hθ hsep hcap
  obtain ⟨h₄,h₄'⟩ := hfour hR hr hr' hru (by positivity) hθ hsep hF hk hsup ha' hi hw
  have h₂B := h₂'.trans ((mul_le_mul_of_nonneg_left ha hN.le).trans
    ((mul_assoc N D V).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ (U*D)) hV.le)))
  have h₄B := h₄'.trans ((show U*(D*V*Real.log (2*R)) = U*D*V*Real.log (2*R)
    by ring).trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (N*D) _) hV.le) hL.le))
  rw [loss, alpha, if_neg hl, if_neg hl, Real.rpow_one, ← mul_assoc]
  exact (div_le_div_of_nonneg_right
    (Chapter20DampedTest.cover hS hm0 hspec (Eventually.of_forall hcov)) hV.le).trans
      (MomentMiddle.pair hV hL (le_of_not_gt hl) hp' hf h₂ h₄ h₂B h₄B)

end
end SedenionicHopf.MomentBandPair
