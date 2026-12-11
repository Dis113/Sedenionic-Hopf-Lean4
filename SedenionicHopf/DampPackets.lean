import SedenionicHopf.DampGaussian
import SedenionicHopf.DampWitness

/-!
# From the normalized test to packets of Lemma 20.16
-/

namespace SedenionicHopf.DampPackets

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

open private OuterTree.integral_sq from SedenionicHopf.OuterTreePlancherel

variable {R r S M A : ℝ} {θ : E} {f : L²} {m : E → ℝ}

/-- The actual packets multiplying the normalized spectrum. -/
private theorem packet (f : L²) (hc : Continuous m)
    (hn : ∀ ξ, 0 ≤ m ξ) (hb : ∀ ξ, m ξ ≤ 1) :
    ∃ a : L², ∀ᵐ ξ, fourier a ξ = (m ξ : ℂ) * fourier f ξ := by
  have h : MemLp (fun ξ => (m ξ : ℂ) * fourier f ξ) 2 volume := by
    refine (Lp.memLp (fourier f)).mono
      ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (fourier f))) ?_
    filter_upwards with ξ
    change ‖(m ξ : ℂ) * fourier f ξ‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ)
  refine ⟨fourier.symm (h.toLp _),?_⟩
  rw [fourier.apply_symm_apply]
  exact h.coeFn_toLp

/-- Transport an inverse Fourier integral of a compact spectrum to L². -/
private theorem lift_wave {D g : E → ℂ} (hD : Continuous D) (hg : Regular R r M A θ g)
    (hθ : ‖θ‖ = 1) :
    ∃ b : L², ⇑b =ᵐ[volume] wave D g ∧ ∀ᵐ ξ, fourier b ξ = g ξ * D ξ := by
  let h : E → ℂ := fun ξ => g ξ * D ξ
  have hc : Continuous h := hg.1.continuous.mul hD
  have ht : HasCompactSupport h := (PacketKernel.compact hθ hg).mul_right
  have hi : Integrable h := hc.integrable_of_hasCompactSupport ht
  have hm : MemLp h 2 volume := hc.memLp_of_hasCompactSupport ht
  let v := hm.toLp h
  have hv : ⇑v =ᵐ[volume] h := hm.coeFn_toLp
  refine ⟨fourier.symm v, ?_, ?_⟩
  · refine (OuterCapPacket.inverse_ae (hi.congr hv.symm)).trans ?_
    filter_upwards with x
    rw [wave,Real.fourierIntegralInv_eq,Real.fourierIntegralInv_eq]
    apply integral_congr_ae
    filter_upwards [hv] with ξ hξ
    rw [hξ]
  · rw [fourier.apply_symm_apply]
    exact hv

/-- Plancherel compares the physical packets without taking any
derivative of the Gaussian error or choosing pointwise inverse values. -/
private theorem difference {a b : L²} {e : E → ℂ}
    (he : ∀ᵐ ξ, fourier (b-a) ξ = e ξ) :
    (∫ x, ‖(b-a) x‖^2) = ∫ ξ, ‖e ξ‖^2 := by
  rw [OuterTree.integral_sq,← fourier.norm_map (b-a),← OuterTree.integral_sq]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [hξ]

/-- Produce both packets, their spectral identities, and the precise
physical error estimate needed for the averaged square function. -/
theorem compare {d : ℕ} {G : E → Source d} {T ε : ℝ} {Φ : E → ℂ}
    (hg : Good T ε G) (hε : ε ≤ 1)
    (hM : 0 ≤ M) (hR : 100*(M+1) ≤ R) (hS : 10 ≤ S)
    (hr : 0.7*R ≤ r) (hu : r ≤ 1.01*R) (hθ : ‖θ‖ = 1)
    (hc : Continuous m) (hn : ∀ ξ, 0 ≤ m ξ) (hb : ∀ ξ, m ξ ≤ 1)
    (hm : ∀ ξ, m ξ ≠ 0 → ξ ∈ cap R r M θ)
    (hΦ : 𝓕 Φ = MeanRemainder.spectrum T S R G)
    (hf : ∀ᵐ ξ, fourier f ξ = factor R r (1+(S^2)⁻¹) * 𝓕 Φ ξ)
    (hk : Regular R r M A θ (main r (1+(S^2)⁻¹) m)) :
    let l := 1+(S^2)⁻¹
    ∃ a b : L², (∀ᵐ ξ, fourier a ξ = (m ξ : ℂ) * fourier f ξ) ∧
      (∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r M θ) ∧
      ⇑b =ᵐ[volume] wave (deconvolved l (field T G)) (main r l m) ∧
      (∫ x, ‖(b-a) x‖^2) ≤ (S^2)⁻¹ := by
  intro l
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  obtain ⟨a,ha⟩ := packet f hc hn hb
  obtain ⟨b,hu',hb'⟩ := lift_wave
    (PacketReconstruction.continuous_D (zero_lt_one.trans_le hl) hg hε) hk hθ
  refine ⟨a,b,ha,?_,hu',?_⟩
  · filter_upwards [ha] with ξ hξ hne
    apply hm ξ
    intro hz
    exact hne (by rw [hξ,hz,Complex.ofReal_zero,zero_mul])
  · refine le_trans (le_of_eq (difference ?_)) (DampGaussian.energy hM hR hS hl hr hu hθ hn hb hm)
    rw [map_sub]
    filter_upwards [ha,hb',hf,Lp.coeFn_sub (fourier b) (fourier a)] with ξ h₁ h₂ h₃ h₄
    rw [h₄,Pi.sub_apply,h₂,h₁,h₃,hΦ,DampPlateau.split hM hR hr hu hθ hm]
    exact sub_sub_cancel _ _

end
end SedenionicHopf.DampPackets
