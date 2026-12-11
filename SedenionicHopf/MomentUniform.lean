import SedenionicHopf.MomentBand
import SedenionicHopf.DampUniform

/-!
# Uniform centered annular bounds in Corollary 20.20
-/

namespace SedenionicHopf.MomentUniform

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms WindowDecay DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {κ μ B p : ℝ}

open private DampUniform.scales from SedenionicHopf.DampUniform

/-- The band estimate for both planar regimes up to the second moment.
One radius threshold works for the entire sum, including its final band. -/
theorem bands (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (C : ℝ)
    (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : E → Source d} {Φ : E → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      let V := S^2/2
      Good (Q^2) (C*Q^14*Real.exp (-B*Q)) G → Integrable Φ →
      𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G → MemLp Φ (ENNReal.ofReal p) volume →
      ∀ i : ℕ, (i:ℝ) ≤ R^2/2 →
        Chapter20Need.part R l V Φ i ≤ K * (Real.log (2*R) ^ MomentPower.loss p *
          (Real.exp (π*l*(R^2-i)/2) / R^2 * ((eLpNorm Φ (ENNReal.ofReal p) volume).toReal /
            V^(1/p)))) ^ MomentPower.alpha p := by
  obtain ⟨M,A,hM,hA,hcover⟩ := DampCover.cover
  obtain ⟨H,hH,hmass⟩ := Chapter20GlobalMass.globalMass hB hκ hμ C
  obtain ⟨P,hP,hpacket⟩ := Chapter20Packet.lemma_20_16 zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) hM.le hA.le zero_le_one hκ hB
    (by positivity : 0 < μ+1) C 14
  obtain ⟨K,hK,hk⟩ := MomentBand.test hM.le hH hP
  refine ⟨K,hK,?_⟩
  filter_upwards [DampUniform.scales hκ hμ M,hmass,hpacket,
    ExponentialAbsorption.eventually_pow_mul_exp_le C 14 hB] with Q hq hm hpack hε
  simp only [neg_zero,zero_mul,Real.exp_zero] at hε
  intro d G Φ S R l V hg hΦ he hmem i hi
  obtain ⟨hR,hR₀,hR',hS,hRS⟩ := hq
  have ht : 1+4*M ≤ 1/2*R := by linarith
  obtain ⟨hl,hu⟩ := PacketEndpoint.scale (show 1 ≤ S by linarith)
  let r := l * Real.sqrt (R^2-i)
  obtain ⟨hr,hr'⟩ := DampCover.radius hR hl hu (Nat.cast_nonneg _) hi
  obtain ⟨s,m,hθ,hsep,hn,hb,hc,hs,hreg,hcov⟩ := hcover hR hl hu (Nat.cast_nonneg _) hi
  have hest := hpack hg hR hR' ht hr hr' s id hθ hsep
    (fun θ => main r l (m θ)) (tube R) hreg
    (fun θ _ => (PacketTube.continuous_tube hR θ).measurable)
    (fun θ _ => PacketTube.tube_nonneg hR θ) (fun θ _ x => by rw [one_mul]; exact le_rfl)
  exact hk hR₀ hS hRS hi hg hε hΦ he (hm hg hΦ he) hp hp' hmem
    s m hθ hsep hn hb hc hs hreg hcov hest

end
end SedenionicHopf.MomentUniform
