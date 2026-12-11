import SedenionicHopf.TubeKernelRescale
import SedenionicHopf.TubeKernelDecay
import SedenionicHopf.TubeKernelTilt

/-!
# Tilted cap kernels for the shift estimate of Theorem 20.19

The rescaled cap has fixed support and a uniformly smooth tilt.
The radial chart for the inverse transform has the same linear part
as the frequency chart. Its translation contributes only a phase.
-/

namespace SedenionicHopf.TubeKernel

open MeasureTheory Metric EuclideanWirtinger HopfCapChart Tube TubeKernelTilt
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n N : ℕ} {R r M A : ℝ} {θ : Source n} {m : Source n → ℂ}

private theorem smooth_point (R r : ℝ) (θ : Source n) : ContDiff ℝ ∞ (point R r θ) := by
  have h : ContDiff ℝ ∞ (fun z : Source n => ⟪z,θ⟫) := contDiff_id.inner ℝ contDiff_const
  exact ((contDiff_const.add (h.div_const _)).smul contDiff_const).add
    (contDiff_id.sub (h.smul contDiff_const))

/-- Compactness of the original multiplier in the ambient frequency space. -/
theorem compact (hθ : ‖θ‖ = 1) (hm : Regular N R r M A θ m) : HasCompactSupport m := by
  refine HasCompactSupport.intro (isCompact_closedBall (r • θ) (M/R + M)) ?_
  intro ξ hξ
  by_contra hn
  obtain ⟨ha,hb⟩ := hm.2.1 ξ hn
  apply hξ
  have he : ξ - r • θ = (⟪ξ,θ⟫ - r) • θ + transverse θ ξ := by
    rw [transverse,sub_smul]
    abel
  rw [mem_closedBall,dist_eq_norm,he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  rw [norm_smul,Real.norm_eq_abs,hθ,mul_one]
  exact ha

private theorem support (hR : 0 < R) (hθ : ‖θ‖ = 1) (hm : Regular N R r M A θ m)
    (p : Params n) :
    tsupport (fun z => (m ∘ point R r θ) z * factor p z) ⊆ closedBall (0 : Source n) (2*M) := by
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
  intro z hz
  change m (point R r θ z) * factor p z = 0
  suffices he : m (point R r θ z) = 0 by rw [he,zero_mul]
  by_contra h
  have hc := coords_le hR hθ (hm.2.1 _ h)
  rw [coords_point hR hθ] at hc
  exact hz (mem_closedBall_zero_iff.mpr hc)

private theorem inverse (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (g : Source n → ℂ)
    (x : Source n) :
    ‖𝓕⁻ g x‖ = R⁻¹ * ‖𝓕⁻ (g ∘ point R r θ) (point R 0 θ x)‖ := by
  have he (z : Source n) : ⟪point R r θ z, x⟫ = r * ⟪x,θ⟫ + ⟪z,point R 0 θ x⟫ := by
    simp only [point, transverse, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x θ]
    ring
  rw [Real.fourierIntegralInv_eq, TubeKernelRescale.rescale θ hθ hR r, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ R⁻¹ by positivity), Real.fourierIntegralInv_eq]
  simp only [he, Real.fourierChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul,
    smul_eq_mul, mul_assoc, Function.comp_apply]
  rw [integral_const_mul, norm_mul, Circle.norm_coe, one_mul]

private theorem weight_le (R : ℝ) (hθ : ‖θ‖ = 1) (x : Source n) :
    weight R 1 θ x ≤ 1 + ‖point R 0 θ x‖ + ‖point R 0 θ x‖ := by
  have he : ‖point R 0 θ x‖ ^ 2 = (|⟪x,θ⟫|/R)^2 + ‖transverse θ x‖ ^ 2 := by
    rw [norm_point _ _ hθ, zero_add, transverse_sq hθ, div_pow, div_pow, sq_abs]
  rw [weight,div_one]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Uniform tube majorant, with no dependence on the direction, location,
width parameter or the particular symbol within the derivative bounds. -/
theorem bound (n : ℕ) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source n), ‖θ‖ = 1 →
      ∀ {l : ℝ}, 1 ≤ l → l ≤ 2 → ∀ h ∈ ball (center r l θ) 1, ∀ m,
      Regular (order n) R r M A θ m → ∀ x, ‖𝓕⁻ (tilted l h m) x‖ ≤ K * tube R θ x := by
  obtain ⟨D,_,hd⟩ := derivatives (n := n) (order n) (2*M) hA
  let K := 3^(order n) * (D * volume.real (closedBall (0 : Source n) (2*M)))
  refine ⟨max K (1+M), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro R hR r θ hθ l hl hu h hh m hm x
  have hr : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨p,hp,he⟩ := normalize hR hθ hl hu hh
  have hf := hm.1.comp (smooth_point R r θ)
  have hb := TubeKernelDecay.bound (hf.mul (smooth p)) (support hr hθ hm p)
    (hd p hp _ hf hm.2.2) (point R 0 θ x)
  have hw := zero_lt_one.trans_le (Tube.one_le hR le_rfl θ x)
  rw [inverse hr hθ, he m, tube, mul_left_comm (max K (1+M))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (weight_le R hθ x) _)
    (norm_nonneg _)).trans (hb.trans (le_max_left _ _))

end
end SedenionicHopf.TubeKernel
