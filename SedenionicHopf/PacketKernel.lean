import SedenionicHopf.PacketRescale
import SedenionicHopf.PacketKernelDecay
import SedenionicHopf.PacketKernelTilt

/-!
# The tilted multiplier kernel for Lemma 20.16

In packet coordinates the frequency width is one. The modulation arising
from translation has absolute value one and the Jacobian contributes
exactly the inverse long scale in the tube kernel.
-/

namespace SedenionicHopf.PacketKernel

open MeasureTheory Metric EuclideanWirtinger Packet PacketKernelTilt
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R r M A : ℝ} {θ : Source 1} {m : Source 1 → ℂ}

theorem smooth_point (R r : ℝ) (θ : Source 1) : ContDiff ℝ ∞ (point R r θ) :=
  ((contDiff_const.add (Complex.reCLM.contDiff.div_const _)).smul contDiff_const).add
    (Complex.imCLM.contDiff.smul contDiff_const)

/-- The unscaled symbol has compact support for every fixed packet. -/
theorem compact (hθ : ‖θ‖ = 1) (hm : Regular R r M A θ m) : HasCompactSupport m := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Source 1) (M/R + |r| + M)) ?_
  intro ξ hξ
  by_contra hn
  obtain ⟨ha,hb⟩ := hm.2.1 ξ hn
  apply hξ
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖ξ‖ = ‖⟪ξ,θ⟫ • θ + ⟪ξ,J θ⟫ • J θ‖ := by rw [PacketChart.expand θ hθ]
    _ ≤ ‖⟪ξ,θ⟫ • θ‖ + ‖⟪ξ,J θ⟫ • J θ‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, norm_smul, J, ComplexStructure.norm_J, hθ, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine add_le_add ?_ hb
      calc
        _ = |⟪ξ,θ⟫ - r + r| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ha le_rfl)

private theorem support (hR : 0 < R) (hθ : ‖θ‖ = 1) (hm : Regular R r M A θ m)
    (p : Params) :
    tsupport (fun z => (m ∘ point R r θ) z * factor p z) ⊆ closedBall (0 : ℂ) (2*M) := by
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
  intro z hz
  change m (point R r θ z) * factor p z = 0
  suffices he : m (point R r θ z) = 0 by rw [he, zero_mul]
  by_contra h
  have hc := hm.2.1 _ h
  have ho : ⟪J θ, θ⟫ = 0 := (real_inner_comm θ _).trans
    ((ComplexStructure.canonical 1).inner_self_J θ)
  have ho' : ⟪θ, J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
  have hj : ‖J θ‖ = 1 := ((ComplexStructure.canonical 1).norm_J θ).trans hθ
  simp only [cap, Set.mem_setOf_eq, point, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ho, ho', hθ, hj, one_pow, mul_one, mul_zero, add_zero,
    zero_add, add_sub_cancel_left, abs_div, abs_of_pos hR, div_le_div_iff_of_pos_right hR] at hc
  apply hz
  rw [mem_closedBall, dist_zero_right, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hc.1 hc.2)

private def dual (R : ℝ) (θ x : Source 1) : ℂ := ⟨⟪x,θ⟫ / R, ⟪x,J θ⟫⟩

private theorem inverse (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (g : Source 1 → ℂ)
    (x : Source 1) :
    ‖𝓕⁻ g x‖ = R⁻¹ * ‖𝓕⁻ (g ∘ point R r θ) (dual R θ x)‖ := by
  have he (z : ℂ) : ⟪point R r θ z, x⟫ = r * ⟪x,θ⟫ + ⟪z,dual R θ x⟫ := by
    rw [point, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm x θ, real_inner_comm x (J θ), Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, dual]
    ring
  rw [Real.fourierIntegralInv_eq, PacketRescale.rescale θ hθ hR r, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ R⁻¹ by positivity), Real.fourierIntegralInv_eq]
  simp only [he, Real.fourierChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    smul_eq_mul, mul_assoc, Function.comp_apply]
  rw [integral_const_mul, norm_mul, Circle.norm_coe, one_mul]

/-- Uniform tube majorant for the inverse transform of every tilted multiplier.
The constant depends only on the support and derivative bounds. -/
theorem bound {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ {l : ℝ}, 1 ≤ l → l ≤ 2 → ∀ h ∈ ball (center r l θ) 1, ∀ m,
      Regular R r M A θ m → ∀ x, ‖𝓕⁻ (tilted l h m) x‖ ≤ K * tube R θ x := by
  obtain ⟨D,hD,hd⟩ := derivatives (2*M) hA
  let K := 3^12 * (D * volume.real (closedBall (0 : ℂ) (2*M)))
  refine ⟨max K (1+M), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro R hR r θ hθ l hl hu h hh m hm x
  have hr : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨p,hp,he⟩ := normalize hR hθ hl hu hh
  have hf := hm.1.comp (smooth_point R r θ)
  have hb := PacketKernelDecay.bound (hf.mul (smooth p)) (support hr hθ hm p)
    (hd p hp _ hf hm.2.2) (dual R θ x)
  have hw : 1 + |(dual R θ x).re| + |(dual R θ x).im| = weight R 1 θ x := by
    simp only [dual, weight, abs_div, abs_of_pos hr, div_one]
  rw [hw, mul_comm] at hb
  have hw' : 0 < weight R 1 θ x ^ 12 := by rw [← hw]; positivity
  rw [inverse hr hθ, he m, tube, mul_left_comm (max K (1+M))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hw']
  exact hb.trans (le_max_left _ _)

end
end SedenionicHopf.PacketKernel
