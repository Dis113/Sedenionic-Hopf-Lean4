import SedenionicHopf.DampBand
import SedenionicHopf.DampCover

/-!
# A uniform estimate on all centered annuli
-/

namespace SedenionicHopf.DampUniform

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms WindowDecay DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {κ μ B : ℝ}

private theorem scales (hκ : 0 < κ) (hμ : 0 < μ) (M : ℝ) :
    ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      1 ≤ R ∧ 100*(M+1) ≤ R ∧ R^2 ≤ (μ+1)*Q ∧ 10 ≤ S ∧ R ≤ S^2 := by
  have hs : Tendsto (width κ) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/2)).const_mul_atTop hκ
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((100*(M+1))^2/μ),
    eventually_ge_atTop ((μ+1)/κ^2),hs.eventually (eventually_ge_atTop 10)]
    with Q hQ ht hu hS
  intro S R
  have hp := zero_lt_one.trans_le hQ
  have he : R^2 = μ*Q+1 := Real.sq_sqrt (by positivity)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hR' : R^2 ≤ (μ+1)*Q := by linarith
  rw [div_le_iff₀ hμ] at ht
  rw [div_le_iff₀ (by positivity : 0 < κ^2)] at hu
  refine ⟨hR,le_of_sq_le_sq (by linarith only [ht,he]) (Real.sqrt_nonneg _),hR',hS,?_⟩
  calc
    R ≤ R^2 := by nlinarith
    _ ≤ (μ+1)*Q := hR'
    _ ≤ Q*κ^2*Q := mul_le_mul_of_nonneg_right hu hp.le
    _ = κ^2 * Q^2 := by ring
    _ ≤ κ^2 * Q^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide)) (sq_nonneg _)
    _ = S^2 := (width_sq _ hp.le).symm

/-- Proves the full band hypothesis used in the first-moment transfer.
One radius threshold works for the entire sum, including its final band. -/
theorem bands (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (C : ℝ) :
    DampSum.Bands B κ μ C := by
  obtain ⟨M,A,hM,hA,hcover⟩ := DampCover.cover
  obtain ⟨H,hH,hmass⟩ := Chapter20GlobalMass.globalMass hB hκ hμ C
  obtain ⟨P,hP,hpacket⟩ := Chapter20Packet.lemma_20_16 zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) hM.le hA.le zero_le_one hκ hB
    (by positivity : 0 < μ+1) C 14
  obtain ⟨K,hK,hk⟩ := DampBand.test hM.le hH hP
  refine ⟨K,hK.le,?_⟩
  filter_upwards [scales hκ hμ M,hmass,hpacket,
    ExponentialAbsorption.eventually_pow_mul_exp_le C 14 hB] with Q hq hm hp hε
  simp only [neg_zero,zero_mul,Real.exp_zero] at hε
  intro d G Φ S R l V hg hΦ he i hi
  obtain ⟨hR,hR₀,hR',hS,hRS⟩ := hq
  have ht : 1+4*M ≤ 1/2*R := by linarith
  obtain ⟨hl,hu⟩ := PacketEndpoint.scale (show 1 ≤ S by linarith)
  let r := l * Real.sqrt (R^2-i)
  obtain ⟨hr,hr'⟩ := DampCover.radius hR hl hu (Nat.cast_nonneg _) hi
  obtain ⟨s,m,hθ,hsep,hn,hb,hc,hs,hreg,hcov⟩ := hcover hR hl hu (Nat.cast_nonneg _) hi
  have hest := hp hg hR hR' ht hr hr' s id hθ hsep
    (fun θ => main r l (m θ)) (tube R) hreg
    (fun θ _ => (PacketTube.continuous_tube hR θ).measurable)
    (fun θ _ => PacketTube.tube_nonneg hR θ) (fun θ _ x => by rw [one_mul]; exact le_rfl)
  exact hk hR₀ hS hRS hi hg hε hΦ he (hm hg hΦ he) s m hθ hsep hn hb hc hs hreg hcov hest

end
end SedenionicHopf.DampUniform
