import SedenionicHopf.PacketEndpoint
import SedenionicHopf.PacketReconstruction
import SedenionicHopf.PacketConvolution
import SedenionicHopf.PacketKernel
import SedenionicHopf.PacketKernelShift

/-!
# Endpoint displacement of a packet and the same bound after averaging
-/

namespace SedenionicHopf.PacketShift

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PacketTube PacketEndpoint PacketReconstruction PacketConvolution
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {G : Source 1 → Source d} {T S ε r R M A : ℝ} {θ : Source 1}

def profile (R r l : ℝ) (θ x : Source 1) : ℝ := tube R θ (x + shift r l θ)

theorem profile_cont (hR : 1 ≤ R) (r l : ℝ) (θ : Source 1) :
    Continuous (profile R r l θ) :=
  (continuous_tube hR θ).comp (continuous_id.add continuous_const)

theorem profile_mass (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (r l : ℝ) :
    Integrable (profile R r l θ) ∧ (∫ x, profile R r l θ x) ≤ mass := by
  obtain ⟨hi,hb⟩ := PacketTube.bound hR hθ
  refine ⟨hi.comp_add_right _, ?_⟩
  unfold profile
  rwa [integral_add_right_eq_self (tube R θ)]

private theorem trace_bound (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z w : Source 1) :
    traceOverlap (1+(S^2)⁻¹) (field T G) z w ≤ 256 := by
  have h := mul_le_mul (density_uniform hg hε S z) (density_uniform hg hε S w)
    (density_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 16)
  exact (traceOverlap_le _ _ _ _).trans (h.trans (by norm_num))

private theorem average {P : Source 1 → ℝ} (hi : Integrable P) (hPm : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (hg : Good T ε G) (hε : ε ≤ 1) (θ : Source 1) (S r u : ℝ) {B : ℝ}
    (h : ∀ h ∈ ball (center r (1+(S^2)⁻¹) θ) 1,
      u ≤ B * ∫ z, P z * traceOverlap (1+(S^2)⁻¹) (field T G) z (z-h)) :
    u ≤ B / volume.real (ball (0 : Source 1) 1) * ∫ z, P z * energy T S r G θ z := by
  let l := 1+(S^2)⁻¹
  let U := ball (center r l θ) 1
  let μ := volume.restrict U
  let q (h z : Source 1) := traceOverlap l (field T G) z (z-h)
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical 1) (BargmannInput.integrable hg hε)
  have hcc := (continuous_traceOverlap l hF).comp
    (show Continuous (fun p : Source 1 × Source 1 => (p.2,p.2-p.1)) from
      continuous_snd.prodMk (continuous_snd.sub continuous_fst))
  simp only [Function.comp_def] at hcc
  have hc : Continuous (Function.uncurry q) := hcc
  haveI : IsFiniteMeasure μ := by
    exact ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hj : Integrable (fun p : Source 1 × Source 1 => P p.2 * q p.1 p.2)
      (μ.prod volume) := by
    have ht := (integrable_const (μ := μ) (256:ℝ)).mul_prod hi
    refine ht.mono' (((hPm.comp measurable_snd).aestronglyMeasurable).mul hc.aestronglyMeasurable) ?_
    filter_upwards with p
    change ‖P p.2 * q p.1 p.2‖ ≤ 256 * P p.2
    have hq : 0 ≤ q p.1 p.2 := traceOverlap_nonneg _ _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg (hn p.2) hq), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    exact trace_bound hg hε S p.2 (p.2-p.1)
  have he : (∫ _h, u ∂μ) ≤ ∫ h, B * ∫ z, P z * q h z ∂volume ∂μ :=
    integral_mono_ae (integrable_const _) (hj.integral_prod_left.const_mul _)
      ((ae_restrict_mem measurableSet_ball).mono h)
  rw [integral_const,smul_eq_mul,integral_const_mul, integral_integral_swap
    (f := fun h z => P z * q h z) hj] at he
  simp_rw [integral_const_mul] at he
  have hv : μ.real Set.univ = volume.real (ball (0 : Source 1) 1) := by
    simp [μ,U,measureReal_def,InnerProductSpace.volume_ball]
  rw [hv] at he
  have hvp : 0 < volume.real (ball (0 : Source 1) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [div_mul_eq_mul_div,le_div_iff₀ hvp,mul_comm u]
  exact he

set_option maxHeartbeats 500000 in
/-- The shift is half the center of the displacement ball, with its sign
fixed by the Fourier convention in the correlation identity. -/
theorem shift34 (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {G : Source 1 → Source d} {T S ε R : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → ∀ r θ, ‖θ‖ = 1 →
      ∀ m, Regular R r M A θ m →
      let l := 1+(S^2)⁻¹
      ∀ x, ‖wave (deconvolved l (field T G)) m x‖^2 ≤
        C * conv (profile R r l θ) (energy T S r G θ) x := by
  obtain ⟨K,hK,hk⟩ := PacketKernel.bound hM hA
  have hv : 0 < volume.real (ball (0 : Source 1) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hm0 := mass_nonneg
  refine ⟨((mass+1)*(K*3^12))^2 / volume.real (ball (0 : Source 1) 1), by positivity, ?_⟩
  intro d G T S ε R hg hε hS hR r θ hθ m hm l x
  let P (z) := profile R r l θ (x-z)
  have hp : ∀ z, 0 ≤ P z := fun _ => tube_nonneg hR _ _
  have hi : Integrable P := (profile_mass hR hθ r l).1.comp_sub_left _
  have ht : (∫ z, P z) ≤ mass :=
    (integral_sub_left_eq_self (μ := volume) (profile R r l θ) x).trans_le
      (profile_mass hR hθ r l).2
  refine average hi ((profile_cont hR r l θ).comp (continuous_const.sub continuous_id)).measurable hp hg hε θ S r _ ?_
  intro h hh
  let cs := ComplexStructure.canonical 1
  let k (z) := correlation cs l (field T G) h (z-(1/2:ℝ) • h)
  let q (z) := traceOverlap l (field T G) z (z-h)
  have hq (z) : ‖k z‖^2 = q z := by
    unfold k q
    rw [correlation_norm_sq, sub_add_cancel,
      show z-(1/2:ℝ) • h-(1/2:ℝ) • h = z-h by module]
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift cs (BargmannInput.integrable hg hε)
  have hcc := (continuous_traceOverlap l hF).comp
    (show Continuous (fun z : Source 1 => (z,z-h)) from
      continuous_id.prodMk (continuous_id.sub continuous_const))
  simp only [Function.comp_def] at hcc
  have hc : Continuous q := hcc
  have hqi : Integrable fun z => P z * q z := by
    refine (hi.mul_const 256).mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖P z * q z‖ ≤ P z * 256
    have hnn : 0 ≤ q z := traceOverlap_nonneg _ _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg (hp z) hnn)]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    exact trace_bound hg hε S z (z-h)
  obtain ⟨hl,hu⟩ := scale hS
  rw [reconstruct (zero_lt_one.trans_le hl) hg hε hm.1.continuous (PacketKernel.compact hθ hm)]
  refine weighted mass_nonneg hi hp ht hqi ?_ (fun _ => traceOverlap_nonneg _ _ _ _)
  intro z
  change ‖k z * 𝓕⁻ (tilted l h m) (x+(1/2:ℝ) • h-z)‖ ≤ K * 3^12 * P z * Real.sqrt (q z)
  rw [norm_mul, ← hq, Real.sqrt_sq (norm_nonneg _), mul_comm ‖k z‖]
  refine mul_le_mul_of_nonneg_right ((hk hR r θ hθ hl hu h hh m hm _).trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply PacketKernelShift.shifted hR hθ _ (x-z+shift r l θ)
  rw [shift, show x + (1/2:ℝ) • h - z - (x-z+(1/2:ℝ) • center r l θ) =
    (1/2:ℝ) • (h-center r l θ) by module, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [mem_ball,dist_eq_norm] at hh
  change ‖h-center r l θ‖ < 1 at hh
  linarith only [hh]

end
end SedenionicHopf.PacketShift
