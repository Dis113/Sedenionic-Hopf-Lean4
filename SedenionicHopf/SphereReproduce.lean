import SedenionicHopf.TubeKernel
import SedenionicHopf.TubeKernelReconstruction
import SedenionicHopf.TubeStability
import SedenionicHopf.OuterCapPacket

/-!
# Reproduction and pointwise domination for Hopf packets in 20.19

A smooth plateau in the cap chart has an inverse transform bounded by
the same positive tube used in the second estimate of `hopfpack39`.
The cap need contain the Fourier support only up to a null set.
-/

namespace SedenionicHopf.SphereReproduce

open MeasureTheory Filter Metric EuclideanWirtinger HopfCapChart Tube
  OuterProjectionFourier
open scoped FourierTransform ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private TubeKernel.inverse TubeKernel.weight_le TubeKernel.smooth_point
  from SedenionicHopf.TubeKernel
open private TubeKernelReconstruction.exchange from SedenionicHopf.TubeKernelReconstruction

variable {n : ℕ} {M : ℝ} {m : Source n → ℂ}

private theorem decay {b : Source n → ℂ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ closedBall 0 M) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Source n, (1 + ‖z‖ + ‖z‖)^(order n) * ‖𝓕⁻ b z‖ ≤ K := by
  have bound (k : ℕ) := (isCompact_closedBall (0 : Source n) M).exists_bound_of_continuousOn
    (hb.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  obtain ⟨A,ha⟩ := bound 0
  obtain ⟨B,hb'⟩ := bound (order n)
  let K := 3^(order n) * (max A B * volume.real (closedBall (0 : Source n) M))
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), fun z => ?_⟩
  refine (TubeKernelDecay.bound (D := max A B) hb hs ?_ z).trans (le_max_left _ _)
  intro k hk w hw
  have hw' : w ∈ closedBall (0 : Source n) M := mem_closedBall_zero_iff.mpr hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact (ha w hw').trans (le_max_left _ _)
  · exact (hb' w hw').trans (le_max_right _ _)

/-- A reproducing multiplier with constants uniform in the scale, radius
and direction. The only geometric parameters are the dimension and cap size. -/
theorem multiplier (n : ℕ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source n), ‖θ‖ = 1 →
      ∃ m : Source n → ℂ, Continuous m ∧ HasCompactSupport m ∧
      (∀ ξ ∈ cap R r M θ, m ξ = 1) ∧ ∀ x, ‖𝓕⁻ m x‖ ≤ K * tube R θ x := by
  let b : ContDiffBump (0 : Source n) := ⟨2*M+1, 2*M+2, by positivity, by linarith⟩
  let ψ : Source n → ℂ := fun z => b z
  have hp : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hz (z : Source n) (hn : z ∉ closedBall (0 : Source n) b.rOut) : ψ z = 0 := by
    simp only [mem_closedBall, not_le] at hn
    simp only [ψ, b.zero_of_le_dist hn.le, Complex.ofReal_zero]
  have hs : tsupport ψ ⊆ closedBall 0 b.rOut :=
    closure_minimal (Function.support_subset_iff'.mpr hz) isClosed_closedBall
  obtain ⟨K,hK,hk⟩ := decay hp hs
  refine ⟨K,hK,?_⟩
  intro R hR r θ hθ
  have hr := zero_lt_one.trans_le hR
  have hc : Continuous (coords R r θ) := by unfold coords transverse; fun_prop
  refine ⟨ψ ∘ coords R r θ, hp.continuous.comp hc, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro ((isCompact_closedBall (0 : Source n) b.rOut).image
      (TubeKernel.smooth_point R r θ).continuous)
    intro ξ hξ
    exact hz _ (fun h => hξ ⟨_,h,point_coords hr hθ r ξ⟩)
  · intro ξ hξ
    have hu : coords R r θ ξ ∈ closedBall (0 : Source n) b.rIn :=
      mem_closedBall_zero_iff.mpr ((coords_le hr hθ hξ).trans (le_add_of_nonneg_right zero_le_one))
    simp only [Function.comp_apply, ψ, b.one_of_mem_closedBall hu, Complex.ofReal_one]
  · intro x
    have he : (ψ ∘ coords R r θ) ∘ point R r θ = ψ :=
      funext fun z => congrArg ψ (coords_point hr hθ r z)
    have hw := zero_lt_one.trans_le (Tube.one_le hR le_rfl θ x)
    rw [TubeKernel.inverse hr hθ, he, tube, mul_left_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (TubeKernel.weight_le R hθ x) _)
      (norm_nonneg _)).trans (hk _)

open private TubeStability.weighted from SedenionicHopf.TubeStability

local notation "L²" => Lp ℂ 2 (volume : Measure (Source n))

/-- Reproduction does not require pointwise support of an arbitrary
representative of the Hilbert-space Fourier transform. -/
private theorem reproduce (hm : Continuous m) (hc : HasCompactSupport m)
    (hk : Integrable (𝓕⁻ m)) (a : L²) (hs : ∀ᵐ ξ, fourier a ξ ≠ 0 → m ξ = 1) :
    ∀ᵐ x, a x = ∫ z, 𝓕⁻ m (x-z) * a z := by
  have hi : Integrable m := hm.integrable_of_hasCompactSupport hc
  have ht : Integrable (𝓕 m) := by
    change Integrable (fun z => 𝓕 m z)
    have hj : Integrable (fun z => 𝓕⁻ m z) := hk
    simpa only [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg] using hj.comp_neg
  have hmul : (fun ξ => fourier a ξ * m ξ) =ᵐ[volume] ⇑(fourier a) := by
    filter_upwards [hs] with ξ hξ
    by_cases h : fourier a ξ = 0
    · rw [h, zero_mul]
    · rw [hξ h, mul_one]
  have hj : MemLp m 2 volume := hm.memLp_of_hasCompactSupport hc
  have hf : Integrable (fourier a) :=
    ((Lp.memLp (fourier a)).integrable_mul hj).congr hmul
  have hv := OuterCapPacket.inverse_ae hf
  rw [fourier.symm_apply_apply] at hv
  filter_upwards [hv] with x hx
  calc
    a x = 𝓕⁻ (fun ξ => fourier a ξ * m ξ) x := by
      rw [hx, Real.fourierIntegralInv_eq, Real.fourierIntegralInv_eq]
      apply integral_congr_ae
      filter_upwards [hmul] with ξ hξ
      rw [hξ]
    _ = ∫ z, 𝓕⁻ m z * 𝓕⁻ (fourier a : Source n → ℂ) (x-z) := by
      rw [TubeKernelReconstruction.exchange hk hf, hm.fourier_inversion_inv hi ht]
    _ = _ := by
      rw [← integral_sub_left_eq_self
        (fun z => 𝓕⁻ m z * 𝓕⁻ (fourier a : Source n → ℂ) (x-z)) volume x]
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      rw [sub_sub_cancel,hz]

/-- The tube average in the second packet estimate controls each packet
pointwise almost everywhere, uniformly over all annuli and directions. -/
theorem bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source n), ‖θ‖ = 1 →
      ∀ a : Lp ℂ 2 (volume : Measure (Source n)),
        (∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r 24 θ) →
        ∀ᵐ x, ‖a x‖^2 ≤ C * TubeStability.average R a θ x := by
  obtain ⟨K,hK,hm⟩ := multiplier n (by norm_num : (0:ℝ) ≤ 24)
  have hm0 := TubeMass.mass_nonneg n
  refine ⟨((TubeMass.mass n + 1)*K)^2, by positivity, ?_⟩
  intro R hR r θ hθ a hs
  obtain ⟨m,hc,ht,hu,hk⟩ := hm hR r θ hθ
  obtain ⟨hp,hb⟩ := TubeMass.bound hR hθ
  have hci : Continuous (𝓕⁻ m) := by
    rw [show 𝓕⁻ m = fun x => 𝓕 m (-x) from
      funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)]
    exact (FourierPositive.continuous_transform (hc.integrable_of_hasCompactSupport ht)).comp
      continuous_neg
  have hj : Integrable (𝓕⁻ m) :=
    (hp.const_mul K).mono' hci.aestronglyMeasurable (Eventually.of_forall hk)
  filter_upwards [reproduce hc ht hj a (hs.mono fun ξ hξ h => hu ξ (hξ h))] with x hx
  rw [hx]
  exact TubeKernelReconstruction.weighted
    (f := fun z => 𝓕⁻ m (x-z) * a z) (q := fun z => ‖a z‖^2) (A := K)
    hm0 (hp.comp_sub_left x) (fun z => tube_nonneg hR θ (x-z))
    ((integral_sub_left_eq_self (tube R θ) volume x).trans_le hb)
    (TubeStability.weighted hR a θ x)
    (fun z => by
      rw [norm_mul, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _))
    (fun _ => sq_nonneg _)

end
end SedenionicHopf.SphereReproduce
