import SedenionicHopf.MomentBandPair
import SedenionicHopf.MomentBandNorm

/-!
# Testing one centered band with the actual packets at every moment from 1 to 2
-/

namespace SedenionicHopf.MomentBand

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms DampPlateau RestrictBands MomentPower
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The certificate for a single band uses the global weighted mass
and Lemma 20.16 on the Gaussian-reweighted multipliers. In particular
no tail estimate or square bound for the centered packets is assumed. -/
theorem test {M H C : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R S T ε A p : ℝ} {d i : ℕ} {G : E → Source d} {Φ : E → ℂ},
      let l := 1 + (S^2)⁻¹
      let r := l * Real.sqrt (R^2-i)
      let V := S^2/2
      100*(M+1) ≤ R → 10 ≤ S → R ≤ S^2 → (i:ℝ) ≤ R^2/2 →
      Good T ε G → ε ≤ 1 → Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum T S R G →
      weighted l Φ ≤ H * V * R^4 → 1 ≤ p → p ≤ 2 → MemLp Φ (ENNReal.ofReal p) volume →
      ∀ (s : Finset E) (m : E → E → ℝ),
        (∀ θ ∈ s, ‖θ‖ = 1) →
        (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
        (∀ θ ∈ s, ∀ ξ, 0 ≤ m θ ξ) → (∀ θ ∈ s, ∀ ξ, m θ ξ ≤ 1) →
        (∀ θ ∈ s, Continuous (m θ)) →
        (∀ θ ∈ s, ∀ ξ, m θ ξ ≠ 0 → ξ ∈ cap R r M θ) →
        (∀ θ ∈ s, Regular R r M A θ (main r l (m θ))) →
        (∀ ξ ∈ thin R l i, 1 ≤ ∑ θ ∈ s, m θ ξ) →
        Chapter20Packet.Estimates C S R s
          (fun θ => wave (deconvolved l (field T G)) (main r l (m θ))) (tube R) →
        Chapter20Need.part R l V Φ i ≤ K * (Real.log (2*R) ^ loss p *
          (Real.exp (π*l*(R^2-i)/2) / R^2 *
            ((eLpNorm Φ (ENNReal.ofReal p) volume).toReal / V^(1/p)))) ^ alpha p := by
  obtain ⟨P,hP,hp⟩ := DampTail.outertail34 hM hH
  obtain ⟨U,hU,ht⟩ := DampTubes.stable hC
  obtain ⟨K,hK,hk⟩ := MomentBandPair.annular hM (show 0 < max P U by positivity)
  refine ⟨K,hK,?_⟩
  intro R S T ε A p d i G Φ l r V hR hS hRS hi hg hε hΦ he hmass hp₁ hp₂ hmem
    s m hθ hsep hn hb hm hc hr hcov hest
  have hR' : 1 ≤ R := by linarith
  have hR0 := zero_lt_one.trans_le hR'
  have hsp : 0 < S := by linarith
  have hV : 0 < V := by unfold V; positivity
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hL : l ≤ 1.01 := by
    have h : (S^2)⁻¹ ≤ (100:ℝ)⁻¹ :=
      (inv_le_inv₀ (by nlinarith) (by norm_num)).mpr (by nlinarith)
    unfold l
    linarith
  obtain ⟨hr₁,hr₂⟩ := DampPlateau.radius hl hL hR0 (Nat.cast_nonneg _) hi
  have hr' : 1/2*R ≤ r := by unfold r; linarith
  have hr'' : r ≤ 2*R := hr₂.trans (mul_le_mul_of_nonneg_right (by norm_num) hR0.le)
  have hs := Chapter20Band.supported hR0 he
  obtain ⟨f,hf,hf₁,hf₂,hf₃⟩ := MomentBandNorm.normalized hR0 hV
    (zero_lt_one.trans_le hp₁) r l hΦ hs hmem
  have htail := hp (θ := id) (s := s) hR' (by linarith : R/2 ≤ r) hr'' hl
    (hL.trans (by norm_num)) hV hθ hsep hΦ hs hmass hf₃
  choose! a b hspec hcap hrep herr using fun θ h =>
    DampPackets.compare hg hε hM hR hS hr₁ hr₂ (hθ θ h) (hm θ h) (hn θ h) (hb θ h)
      (hc θ h) he hf₂ (hr θ h)
  obtain ⟨hi',hu⟩ := ht hR' hS hRS hθ hsep hrep herr hest
  have hd := htail.trans (mul_le_mul_of_nonneg_right (le_max_left P U) hV.le)
  have ha := (DampTail.energy (θ := id) hR' hcap
    (fun θ h => Eventually.of_forall fun ξ => by
      rw [abs_of_nonneg (hn θ h ξ)]; exact hb θ h ξ) hspec).trans hd
  have hlog : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  have htest := hk hR' hr' (by linarith : 1+4*M ≤ r) hr'' hV hp₁ hp₂ s a f m
    (thin R l i) (measurableSet_thin _ _ _) hf (fun ξ => (factor R r l : ℂ) * 𝓕 Φ ξ)
    (continuous_const.mul (FourierPositive.continuous_transform hΦ)) hf₂ hm hn hc hspec hcov
    hθ hsep hcap ha hi' (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right P U) hV.le) hlog)) hd
  obtain ⟨he₁,he₂⟩ := DampNormalized.identities (V := V) hl hi hf₃
  rw [he₂,hf₁,he₁] at htest
  exact htest

end
end SedenionicHopf.MomentBand
