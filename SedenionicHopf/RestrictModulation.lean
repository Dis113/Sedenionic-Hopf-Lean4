import SedenionicHopf.FourierPositive
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fourier samples as matrix coefficients

Factor an integrable function as `g * conj h` by splitting its modulus
equally between the two factors. Multiplication by positive Fourier
characters on `L²` then gives the negative sign in the Fourier integral.
-/

namespace SedenionicHopf.RestrictModulation

open MeasureTheory FourierPositive
open scoped InnerProductSpace FourierTransform ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

private theorem norm_sq (v : H) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  simp_rw [inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
private theorem phase_mem (a : E) (v : H) :
    MemLp (fun x => phase x a * v x) 2 (volume : Measure E) := by
  have hpair : Continuous (fun x : E => (x, a)) := continuous_id.prodMk continuous_const
  have hc := (continuous_phase (V := E)).comp hpair
  change Continuous (fun x => phase x a) at hc
  refine (Lp.memLp v).congr_norm ?_ ?_
  · exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  · filter_upwards [] with x
    change ‖v x‖ = ‖phase x a * v x‖
    rw [norm_mul, norm_phase, one_mul]

private def act (a : E) (v : H) : H :=
  (phase_mem a v).toLp _

private theorem act_ae (a : E) (v : H) :
    ⇑(act a v) =ᵐ[volume] fun x => phase x a * v x :=
  (phase_mem a v).coeFn_toLp

private theorem act_comp (a b : E) (v : H) : act a (act b v) = act (a + b) v := by
  apply Lp.ext
  filter_upwards [act_ae a (act b v), act_ae b v, act_ae (a+b) v] with x ha hb hab
  simp only [ha, hb, hab, phase, inner_add_right, Real.fourierChar.map_add_eq_mul,
    Circle.coe_mul, mul_assoc]

private theorem act_zero (v : H) : act 0 v = v := by
  apply Lp.ext
  filter_upwards [act_ae 0 v] with x hx
  simp [hx, phase]

private def modulation (a : E) : H ≃ₗᵢ[ℂ] H where
  toFun := act a
  invFun := act (-a)
  left_inv v := by rw [act_comp, neg_add_cancel, act_zero]
  right_inv v := by rw [act_comp, add_neg_cancel, act_zero]
  map_add' v w := by
    apply Lp.ext
    filter_upwards [act_ae a (v+w), Lp.coeFn_add v w, Lp.coeFn_add (act a v) (act a w),
      act_ae a v, act_ae a w] with x havw hvw hsum hv hw
    simp only [havw, hvw, hsum, Pi.add_apply, hv, hw, mul_add]
  map_smul' c v := by
    change act a (c • v) = c • act a v
    apply Lp.ext
    filter_upwards [act_ae a (c • v), Lp.coeFn_smul c v, Lp.coeFn_smul c (act a v),
      act_ae a v] with x hav hcv hca hv
    simp only [hav, hcv, hca, Pi.smul_apply, hv, smul_eq_mul, mul_left_comm]
  norm_map' v := by
    change ‖act a v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq, norm_sq]
    apply integral_congr_ae
    filter_upwards [act_ae a v] with x hx
    simp [hx]

/-- Integrable functions have Fourier coefficients of a unitary representation
whose two defining vectors have squared norm equal to the L¹ mass. -/
theorem representation {w : E → ℂ} (hw : Integrable w) :
    ∃ (g h : H) (U : E → H ≃ₗᵢ[ℂ] H),
      ‖g‖ ^ 2 = (∫ x, ‖w x‖) ∧ ‖h‖ ^ 2 = (∫ x, ‖w x‖) ∧
      (∀ a b v, U a (U b v) = U (a+b) v) ∧ (∀ a, ⟪U a h, g⟫_ℂ = 𝓕 w a) := by
  let q : E → ℂ := fun x => (Real.sqrt ‖w x‖ : ℂ)
  let p : E → ℂ := fun x => w x / q x
  have hq : AEMeasurable q :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable hw.aemeasurable.norm.sqrt
  have hp : AEMeasurable p := hw.aemeasurable.div hq
  have hqs (x : E) : ‖q x‖ ^ 2 = ‖w x‖ := by
    unfold q
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hps (x : E) : ‖p x‖ ^ 2 = ‖w x‖ := by
    by_cases hz : w x = 0
    · simp [p, hz]
    · simp only [p, norm_div, div_pow, hqs]
      rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  have he (x : E) : conj (q x) * p x = w x := by
    by_cases hz : w x = 0
    · simp [p, hz]
    have hne : q x ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (norm_pos_iff.mpr hz)).ne'
    unfold p
    rw [show conj (q x) = q x from Complex.conj_ofReal _, mul_div_cancel₀ _ hne]
  have hmem {f : E → ℂ} (hf : AEMeasurable f) (hs : ∀ x, ‖f x‖ ^ 2 = ‖w x‖) :
      MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    simp_rw [hs]
    exact hw.norm
  have hp' := hmem hp hps
  have hq' := hmem hq hqs
  have hn {f : E → ℂ} (hf : MemLp f 2 volume) (hs : ∀ x, ‖f x‖ ^ 2 = ‖w x‖) :
      ‖hf.toLp f‖ ^ 2 = (∫ x, ‖w x‖) := by
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    exact (congrArg (fun z : ℂ => ‖z‖ ^ 2) hx).trans (hs x)
  refine ⟨hp'.toLp p, hq'.toLp q, modulation, hn hp' hps, hn hq' hqs, act_comp, ?_⟩
  intro a
  rw [L2.inner_def, ← transform_volume, transform_eq]
  apply integral_congr_ae
  filter_upwards [act_ae a (hq'.toLp q), hq'.coeFn_toLp, hp'.coeFn_toLp] with x ha hx hy
  change ⟪act a (hq'.toLp q) x, hp'.toLp p x⟫_ℂ = _
  rw [ha, hx, hy, RCLike.inner_apply', map_mul, mul_assoc, he]

end
end SedenionicHopf.RestrictModulation
