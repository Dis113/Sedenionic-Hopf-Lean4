import SedenionicHopf.TubeEndEnergy
import SedenionicHopf.TubeKernelReconstruction
import SedenionicHopf.TubeSumConvolution
import SedenionicHopf.TubeKernel
import SedenionicHopf.TubeEndAverage

/-!
# Endpoint displacement of a packet and the same bound after averaging
-/

namespace SedenionicHopf.TubeEndShift

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Tube HopfCapChart TubeMass TubeEndEnergy TubeKernelReconstruction TubeSumConvolution
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T S ε r R M A : ℝ} {θ : Source n}

private theorem trace_bound (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z w : Source n) :
    traceOverlap (1+(S^2)⁻¹) (field T G) z w ≤ (densityBound n)^2 := by
  have h := mul_le_mul (density_uniform hg hε S z) (density_uniform hg hε S w)
    (density_nonneg _ _ _) (show 0 ≤ densityBound n from sq_nonneg _)
  exact (traceOverlap_le _ _ _ _).trans (h.trans_eq (sq _).symm)

private theorem average {P : Source n → ℝ} (hi : Integrable P) (hPm : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (hg : Good T ε G) (hε : ε ≤ 1) (θ : Source n) (S r u : ℝ) {B : ℝ}
    (h : ∀ h ∈ ball (center r (1+(S^2)⁻¹) θ) 1,
      u ≤ B * ∫ z, P z * traceOverlap (1+(S^2)⁻¹) (field T G) z (z-h)) :
    u ≤ B / volume.real (ball (0 : Source n) 1) * ∫ z, P z * energy T S r G θ z := by
  let l := 1+(S^2)⁻¹
  let U := ball (center r l θ) 1
  let μ := volume.restrict U
  let q (h z : Source n) := traceOverlap l (field T G) z (z-h)
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical n) (BargmannInput.integrable hg hε)
  have hcc := (continuous_traceOverlap l hF).comp
    (show Continuous (fun p : Source n × Source n => (p.2,p.2-p.1)) from
      continuous_snd.prodMk (continuous_snd.sub continuous_fst))
  simp only [Function.comp_def] at hcc
  have hc : Continuous (Function.uncurry q) := hcc
  haveI : IsFiniteMeasure μ := by
    exact ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hj : Integrable (fun p : Source n × Source n => P p.2 * q p.1 p.2)
      (μ.prod volume) := by
    have ht := (integrable_const (μ := μ) ((densityBound n)^2:ℝ)).mul_prod hi
    refine ht.mono' (((hPm.comp measurable_snd).aestronglyMeasurable).mul hc.aestronglyMeasurable) ?_
    filter_upwards with p
    change ‖P p.2 * q p.1 p.2‖ ≤ (densityBound n)^2 * P p.2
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
  have hv : μ.real Set.univ = volume.real (ball (0 : Source n) 1) := by
    simp only [μ,U,measureReal_def,Measure.restrict_apply_univ,Measure.addHaar_ball_center]
  rw [hv] at he
  have hvp : 0 < volume.real (ball (0 : Source n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [div_mul_eq_mul_div,le_div_iff₀ hvp,mul_comm u]
  exact he

set_option maxHeartbeats 500000 in
/-- The shift is half the center of the displacement ball, with its sign
fixed by the Fourier convention in the correlation identity. -/
private theorem pointwise (n : ℕ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {G : Source n → Source d} {T S ε R : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → ∀ r θ, ‖θ‖ = 1 →
      ∀ m, Regular (Tube.order n) R r M A θ m →
      let l := 1+(S^2)⁻¹
      ∀ x, ‖wave (deconvolved l (field T G)) m x‖^2 ≤
        C * conv (profile R r l θ) (energy T S r G θ) x := by
  obtain ⟨K,hK,hk⟩ := TubeKernel.bound n hM hA
  have hv : 0 < volume.real (ball (0 : Source n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hm0 := mass_nonneg n
  refine ⟨((mass n+1)*(K*3^(Tube.order n)))^2 / volume.real (ball (0 : Source n) 1), by positivity, ?_⟩
  intro d G T S ε R hg hε hS hR r θ hθ m hm l x
  let P (z) := profile R r l θ (x-z)
  have hp : ∀ z, 0 ≤ P z := fun _ => tube_nonneg hR _ _
  have hi : Integrable P := (profile_mass hR hθ r l).1.comp_sub_left _
  have ht : (∫ z, P z) ≤ mass n :=
    (integral_sub_left_eq_self (μ := volume) (profile R r l θ) x).trans_le
      (profile_mass hR hθ r l).2
  refine average hi ((profile_cont hR r l θ).comp (continuous_const.sub continuous_id)).measurable hp hg hε θ S r _ ?_
  intro h hh
  let cs := ComplexStructure.canonical n
  let k (z) := correlation cs l (field T G) h (z-(1/2:ℝ) • h)
  let q (z) := traceOverlap l (field T G) z (z-h)
  have hq (z) : ‖k z‖^2 = q z := by
    unfold k q
    rw [correlation_norm_sq, sub_add_cancel,
      show z-(1/2:ℝ) • h-(1/2:ℝ) • h = z-h by module]
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift cs (BargmannInput.integrable hg hε)
  have hcc := (continuous_traceOverlap l hF).comp
    (show Continuous (fun z : Source n => (z,z-h)) from
      continuous_id.prodMk (continuous_id.sub continuous_const))
  simp only [Function.comp_def] at hcc
  have hc : Continuous q := hcc
  have hqi : Integrable fun z => P z * q z := by
    refine (hi.mul_const ((densityBound n)^2)).mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖P z * q z‖ ≤ P z * (densityBound n)^2
    have hnn : 0 ≤ q z := traceOverlap_nonneg _ _ _ _
    rw [Real.norm_of_nonneg (mul_nonneg (hp z) hnn)]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    exact trace_bound hg hε S z (z-h)
  obtain ⟨hl,hu⟩ := scale hS
  rw [reconstruct (zero_lt_one.trans_le hl) hg hε hm.1.continuous (TubeKernel.compact hθ hm)]
  refine weighted hm0 hi hp ht hqi ?_ (fun _ => traceOverlap_nonneg _ _ _ _)
  intro z
  change ‖k z * 𝓕⁻ (tilted l h m) (x+(1/2:ℝ) • h-z)‖ ≤ K * 3^(Tube.order n) * P z * Real.sqrt (q z)
  rw [norm_mul, ← hq, Real.sqrt_sq (norm_nonneg _), mul_comm ‖k z‖]
  refine mul_le_mul_of_nonneg_right ((hk hR r θ hθ hl hu h hh m hm _).trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply TubeEndKernelShift.shifted hR hθ _ (x-z+shift r l θ)
  rw [shift, show x + (1/2:ℝ) • h - z - (x-z+(1/2:ℝ) • center r l θ) =
    (1/2:ℝ) • (h-center r l θ) by module, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [mem_ball,dist_eq_norm] at hh
  change ‖h-center r l θ‖ < 1 at hh
  linarith only [hh]

/-- Both forms of the main packet in (hopfpack39) are dominated by the
same convolution of the displaced tube with the endpoint density. -/
theorem shift34 (n : ℕ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {G : Source n → Source d} {T S ε R : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → ∀ r θ, ‖θ‖ = 1 →
      ∀ m, Regular (Tube.order n) R r M A θ m →
      let l := 1+(S^2)⁻¹
      ∀ x, ‖wave (deconvolved l (field T G)) m x‖^2 ≤
          C * conv (profile R r l θ) (energy T S r G θ) x ∧
        conv (tube R θ) (fun y => ‖wave (deconvolved l (field T G)) m y‖^2) x ≤
          C * conv (profile R r l θ) (energy T S r G θ) x := by
  obtain ⟨C,hC,h⟩ := pointwise n hM hA
  let D : ℝ := 1*C*(2^(Tube.order n+1)*mass n)
  have hm0 := mass_nonneg n
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C+D, add_pos_of_pos_of_nonneg hC hD, ?_⟩
  intro d G T S ε R hg hε hS hR r θ hθ m hm l x
  have hp : 0 ≤ conv (profile R r l θ) (energy T S r G θ) x :=
    TubeSumConvolution.nonneg (fun _ => tube_nonneg hR _ _) (TubeEndEnergy.nonneg _ _ _ _ _) x
  have hh := h hg hε hS hR r θ hθ m hm
  constructor
  · exact (hh x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hp)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hp)
    exact TubeEndAverage.bound (s := shift r l θ) hR hθ hC.le zero_le_one
      (TubeEndEnergy.integrable hg hε hS r θ) (TubeEndEnergy.nonneg _ _ _ _ _)
      (tube_nonneg hR θ) (fun _ => sq_nonneg _) (fun _ => by rw [one_mul]) hh x

end
end SedenionicHopf.TubeEndShift
