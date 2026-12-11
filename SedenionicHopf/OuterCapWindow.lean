import SedenionicHopf.OuterProjectionSupport
import SedenionicHopf.OuterWindow
import SedenionicHopf.FourierScaling
import SedenionicHopf.GaussianSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A real band-limited window for the directional testing argument

Invert a real even bump in the unit ball and normalize in the physical
plane. Translation only changes the Fourier phase. Dilation gives
exactly the frequency width used in the half-plane restriction.
-/

namespace SedenionicHopf.OuterCapWindow

open MeasureTheory Filter EuclideanWirtinger OuterWindow FourierScaling GaussianSchwartz
  OuterProjectionSupport
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterProjectionFourier.test from SedenionicHopf.OuterProjectionFourier

local notation "E" => Source 1

private theorem real_part (g : 𝓢(E, ℂ)) (hg : ∀ x, conj (g x) = g x) :
    ∃ u : 𝓢(E, ℝ), ∀ x, (u x : ℂ) = g x := by
  let u : E → ℝ := fun x => (g x).re
  have hd : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp g.smooth'
  have he : (fun x => (u x : ℂ)) = (g : E → ℂ) :=
    funext fun x => Complex.conj_eq_iff_re.mp (hg x)
  refine ⟨⟨u,hd,?_⟩, fun x => congrFun he x⟩
  intro k n
  obtain ⟨C,hC⟩ := g.decay' k n
  refine ⟨C,fun x => ?_⟩
  have ht : ‖iteratedFDeriv ℝ n (fun z => (u z : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ n u x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)
  rw [he] at ht
  rw [← ht]
  exact hC x

private theorem seed :
    ∃ u : 𝓢(E, ℝ), 𝓕 (ofRealSchwartz u) 0 = 1 ∧
      ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz u) ξ = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1/2,1,by norm_num,by norm_num⟩
  let t := OuterProjectionFourier.test b b.contDiff b.hasCompactSupport
  let T : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) := SchwartzMap.fourierTransformCLE ℂ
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
  obtain ⟨u,hu⟩ := real_part g hg
  have he : (ofRealSchwartz u : E → ℂ) = g := funext hu
  have hs (ξ) : 𝓕 (ofRealSchwartz u) ξ = (b ξ : ℂ) := by
    rw [he]
    exact congrArg (fun v : 𝓢(E, ℂ) => v ξ) (T.apply_symm_apply t)
  refine ⟨u,?_,fun ξ hξ => ?_⟩
  · rw [hs, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
      Complex.ofReal_one]
  · rw [hs, b.zero_of_le_dist (by rw [dist_zero_right]; exact hξ), Complex.ofReal_zero]

/-- A normalized real Schwartz window with its literal Fourier integral
vanishing outside the open unit ball, including the boundary. -/
theorem normalized :
    ∃ χ : 𝓢(E, ℝ), (∫ z, χ z^2) = 1 ∧
      ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz χ) ξ = 0 := by
  obtain ⟨u,h₀,hs⟩ := seed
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
  refine ⟨c • u,?_,fun ξ hξ => ?_⟩
  · change (∫ x, (c * u x)^2) = 1
    simp_rw [mul_pow, integral_const_mul]
    change (Real.sqrt M)⁻¹ ^ 2 * M = 1
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  · have he : 𝓕 (ofRealSchwartz (c • u)) ξ = (c : ℂ) * 𝓕 (ofRealSchwartz u) ξ := by
      rw [← FourierPositive.transform_volume, ← FourierPositive.transform_volume,
        FourierPositive.transform_eq, FourierPositive.transform_eq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change _ * ((c * u x : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, mul_left_comm]
      rfl
    rw [he,hs ξ hξ,mul_zero]

local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- A single translated and dilated window has the required spectral
lower bound in every unit direction at once. -/
theorem scaled_packet {χ : 𝓢(E, ℝ)} (hs : ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (ofRealSchwartz χ) ξ = 0)
    {R : ℝ} (hR : 0 < R) (y : E) :
    ∃ h : L², (∀ᵐ x, h x = (χ (scaled R y x) : ℂ)) ∧
      ∀ θ : E, ‖θ‖ = 1 → Supported θ (-(1/R)) h := by
  let d := dilate (ofRealSchwartz χ) R hR
  let v (x : E) := d (x-y)
  have hi : Integrable v := d.integrable.comp_sub_right y
  have ht : MemLp v 2 volume :=
    (d.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume y)
  let h := ht.toLp v
  have he : ⇑h =ᵐ[volume] v := ht.coeFn_toLp
  refine ⟨h,he,fun θ hθ => ?_⟩
  filter_upwards [OuterProjectionIntegral.fourier_integrable_ae h (hi.congr he.symm)]
    with ξ hξ hlt
  have hn : 1 ≤ ‖R • ξ‖ := by
    have hb := abs_real_inner_le_norm ξ θ
    rw [hθ,mul_one] at hb
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm, ← div_le_iff₀ hR]
    exact (le_of_lt (neg_lt_neg hlt) |>.trans' (by rw [neg_neg])).trans
      ((neg_le_abs _).trans hb)
  have hd : 𝓕 d ξ = 0 := by
    rw [show d = _ from rfl, fourier_dilate, hs _ hn, smul_zero]
  have hv : 𝓕 v ξ = 0 := by
    have ha := congrFun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ E) d (-y)) ξ
    change 𝓕 (fun x => d (x + -y)) ξ = _ • 𝓕 d ξ at ha
    rw [hd, smul_zero] at ha
    simpa only [v,sub_eq_add_neg] using ha
  rw [hξ, ← hv, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- Existence of the normalized window in the form needed for the tail pairing. -/
theorem window :
    ∃ χ : 𝓢(E, ℝ), (∫ z, χ z^2) = 1 ∧ ∀ {R : ℝ}, 0 < R →
      ∀ y θ : E, ‖θ‖ = 1 → ∃ h : L²,
        (∀ᵐ x, h x = (χ (scaled R y x) : ℂ)) ∧ Supported θ (-(1/R)) h := by
  obtain ⟨χ,hn,hs⟩ := normalized
  refine ⟨χ,hn,?_⟩
  intro R hR y θ hθ
  obtain ⟨h,he,hb⟩ := scaled_packet hs hR y
  exact ⟨h,he,hb θ hθ⟩

end
end SedenionicHopf.OuterCapWindow
