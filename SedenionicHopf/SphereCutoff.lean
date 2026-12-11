import SedenionicHopf.SphereWindow
import SedenionicHopf.OuterProjectionSupport
import SedenionicHopf.FourierScaling
import SedenionicHopf.GaussianSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A normalized real cutoff in every complex dimension for Theorem 20.19

The inverse transform of a real even bump is real. Normalize its square
integral, then use the dilation formula to obtain the same support bound
at every center and in every unit direction.
-/

namespace SedenionicHopf.SphereCutoff

open MeasureTheory EuclideanWirtinger SphereWindow FourierScaling GaussianSchwartz
  OuterProjectionSupport
open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterProjectionFourier.test from SedenionicHopf.OuterProjectionFourier

variable {n : ℕ}
local notation "E" => Source n

private theorem seed (n : ℕ) :
    ∃ u : 𝓢(Source n, ℝ), 𝓕 (ofRealSchwartz u) 0 = 1 ∧
      ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz u) ξ = 0 := by
  let b : ContDiffBump (0 : Source n) := ⟨1/2,1,by norm_num,by norm_num⟩
  let t := OuterProjectionFourier.test b b.contDiff b.hasCompactSupport
  let T : 𝓢(Source n, ℂ) ≃L[ℂ] 𝓢(Source n, ℂ) := SchwartzMap.fourierTransformCLE ℂ
  let g := T.symm t
  have hg (x) : conj (g x) = g x := by
    have he : g x = ∫ ξ, FourierPositive.phase x ξ * (b ξ : ℂ) := by
      change (SchwartzMap.fourierTransformCLE ℂ).symm t x = _
      rw [SchwartzMap.fourierTransformCLE_symm_apply, Real.fourierIntegralInv_eq]
      simp only [Circle.smul_def, smul_eq_mul, FourierPositive.phase, real_inner_comm]
      rfl
    rw [he, ← integral_conj, ← integral_neg_eq_self
      (fun ξ => FourierPositive.phase x ξ * (b ξ : ℂ)) volume]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [b.neg, map_mul, Complex.conj_ofReal, FourierPositive.phase,
      inner_neg_right, Circle.starRingEnd_addChar]
  let u := SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℝ).comp Complex.reCLM)
    (Function.HasTemperateGrowth.const (1 : ℝ)) g
  have he : (ofRealSchwartz u : Source n → ℂ) = g := by
    funext x
    change (((g x).re * 1 : ℝ) : ℂ) = g x
    rw [mul_one]
    exact Complex.conj_eq_iff_re.mp (hg x)
  have hs (ξ) : 𝓕 (ofRealSchwartz u) ξ = (b ξ : ℂ) := by
    rw [he]
    exact congrArg (fun v : 𝓢(Source n, ℂ) => v ξ) (T.apply_symm_apply t)
  refine ⟨u, ?_, fun ξ hξ => ?_⟩
  · rw [hs, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
      Complex.ofReal_one]
  · rw [hs, b.zero_of_le_dist (by rw [dist_zero_right]; exact hξ), Complex.ofReal_zero]

/-- A real Schwartz window of unit square integral. Its Fourier transform
vanishes on the boundary of the unit ball as well as outside it. -/
theorem exists_window (n : ℕ) :
    ∃ χ : 𝓢(Source n, ℝ), Integrable (fun x => χ x ^ 2) ∧ (∫ x, χ x ^ 2) = 1 ∧
      ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz χ) ξ = 0 := by
  obtain ⟨u,h₀,hs⟩ := seed n
  have hn : ∃ z, u z ≠ 0 := by
    by_contra! h
    simp only [Real.fourierIntegral_eq, ofRealSchwartz_apply, h, Complex.ofReal_zero,
      smul_zero, integral_zero, zero_ne_one] at h₀
  obtain ⟨z,hz⟩ := hn
  let M := ∫ x, u x^2
  have hm : 0 < M := integral_pos_of_integrable_nonneg_nonzero
    (u.continuous.pow 2) (u.memLp 2 volume).integrable_sq
    (fun _ => sq_nonneg _) (pow_ne_zero _ hz)
  let c := (Real.sqrt M)⁻¹
  refine ⟨c • u, ((c • u).memLp 2 volume).integrable_sq, ?_, fun ξ hξ => ?_⟩
  · change (∫ x, (c * u x)^2) = 1
    simp_rw [mul_pow, integral_const_mul]
    change (Real.sqrt M)⁻¹ ^ 2 * M = 1
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  · have he : (ofRealSchwartz (c • u) : Source n → ℂ) =
        (c : ℂ) • (ofRealSchwartz u : Source n → ℂ) := by
      funext x
      exact Complex.ofReal_mul c (u x)
    rw [he]
    have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
      (innerₗ (Source n)) (ofRealSchwartz u) (c : ℂ)) ξ
    change 𝓕 ((c : ℂ) • (ofRealSchwartz u : Source n → ℂ)) ξ =
      (c : ℂ) • 𝓕 (ofRealSchwartz u) ξ at h
    rw [h, hs ξ hξ, smul_zero]

/-- The translated cutoff has literal Fourier radius at most 1/R. -/
theorem scaled_support {χ : 𝓢(E, ℝ)}
    (hs : ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz χ) ξ = 0)
    {R : ℝ} (hR : 0 < R) (y ξ : E) (hξ : 1/R ≤ ‖ξ‖) :
    𝓕 (fun x => (χ (scaled R y x) : ℂ)) ξ = 0 := by
  let d := dilate (ofRealSchwartz χ) R hR
  have hn : 1 ≤ ‖R • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm, ← div_le_iff₀ hR]
    exact hξ
  have hd : 𝓕 d ξ = 0 := by
    unfold d
    rw [fourier_dilate, hs _ hn, smul_zero]
  have ha := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) d (-y)) ξ
  change 𝓕 (fun x => d (x + -y)) ξ = _ • 𝓕 d ξ at ha
  rw [hd, smul_zero] at ha
  change 𝓕 (fun x => d (x-y)) ξ = 0
  simpa only [sub_eq_add_neg] using ha

/-- One L² representative has the required support in every unit direction. -/
theorem scaled_packet {χ : 𝓢(E, ℝ)}
    (hs : ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz χ) ξ = 0)
    {R : ℝ} (hR : 0 < R) (y : E) :
    ∃ h : Lp ℂ 2 (volume : Measure E), (∀ᵐ x, h x = (χ (scaled R y x) : ℂ)) ∧
      ∀ θ : E, ‖θ‖ = 1 → Supported θ (-(1/R)) h := by
  let d := dilate (ofRealSchwartz χ) R hR
  let v (x : E) := d (x-y)
  have hi : Integrable v := d.integrable.comp_sub_right y
  have ht : MemLp v 2 volume :=
    (d.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume y)
  let h := ht.toLp v
  have he : ⇑h =ᵐ[volume] v := ht.coeFn_toLp
  refine ⟨h, he, fun θ hθ => ?_⟩
  filter_upwards [OuterProjectionIntegral.fourier_integrable_ae h (hi.congr he.symm)]
    with ξ hξ hlt
  have hb := abs_real_inner_le_norm ξ θ
  rw [hθ, mul_one] at hb
  have hn : 1/R ≤ ‖ξ‖ :=
    (le_of_lt (neg_lt_neg hlt) |>.trans' (by rw [neg_neg])).trans ((neg_le_abs _).trans hb)
  rw [hξ, ← scaled_support hs hR y ξ hn, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  rfl

end
end SedenionicHopf.SphereCutoff
