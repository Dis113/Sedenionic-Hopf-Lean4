import SedenionicHopf.ComplexStructure
import SedenionicHopf.FourierPositive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual Bargmann integral of integrable bounded-support data

The input measure is allowed to be a restriction to a ball. Its support
bound and the integrability of the input are enough for every integral
and continuity assertion below; no correlation formula is assumed.
-/

namespace SedenionicHopf.BargmannIntegral

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ComplexConjugate BigOperators Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The literal coherent exponential in the manuscript's Bargmann integral. -/
def coherent (cs : ComplexStructure V) (x w : V) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * cs.hermitian x w)

/-- Scalar Bargmann integration. The Gaussian input weight can be included in `g`. -/
def scalar (cs : ComplexStructure V) (μ : Measure V) (g : V → ℂ) (x : V) : ℂ :=
  ∫ w, coherent cs x w * g w ∂μ

/-- The finite vector of actual coordinate integrals. -/
def vector {d : ℕ} (cs : ComplexStructure V) (μ : Measure V)
    (g : V → Fin d → ℂ) (x : V) (j : Fin d) : ℂ :=
  scalar cs μ (fun w => g w j) x

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_coherent (cs : ComplexStructure V) :
    Continuous (fun p : V × V => coherent cs p.1 p.2) := by
  exact Complex.continuous_exp.comp (continuous_const.mul cs.continuous_hermitian)

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_coherent (cs : ComplexStructure V) (x w : V) :
    ‖coherent cs x w‖ = Real.exp (Real.pi * ⟪x, w⟫) := by
  simp [coherent, Complex.norm_exp, Complex.mul_re, cs.hermitian_re]

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_coherent_le (cs : ComplexStructure V) (x w : V) {T : ℝ}
    (hw : ‖w‖ ≤ T) :
    ‖coherent cs x w‖ ≤ Real.exp (Real.pi * ‖x‖ * T) := by
  rw [norm_coherent]
  apply Real.exp_le_exp.mpr
  calc
    Real.pi * ⟪x, w⟫ ≤ Real.pi * (‖x‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm x w) Real.pi_pos.le
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hw
        (mul_nonneg Real.pi_pos.le (norm_nonneg x))

theorem integrable_coherent_mul (cs : ComplexStructure V) {μ : Measure V}
    {g : V → ℂ} (hg : Integrable g μ) {T : ℝ}
    (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (x : V) :
    Integrable (fun w => coherent cs x w * g w) μ := by
  apply (hg.norm.const_mul (Real.exp (Real.pi * ‖x‖ * T))).mono'
    (((continuous_coherent cs).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
  filter_upwards [hT] with w hw
  change ‖coherent cs x w * g w‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_coherent_le cs x w hw) (norm_nonneg _)

theorem norm_scalar_le (cs : ComplexStructure V) {μ : Measure V}
    {g : V → ℂ} (hg : Integrable g μ) {T : ℝ}
    (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) (x : V) :
    ‖scalar cs μ g x‖ ≤ Real.exp (Real.pi * ‖x‖ * T) * ∫ w, ‖g w‖ ∂μ := by
  calc
    ‖scalar cs μ g x‖ ≤ ∫ w, ‖coherent cs x w * g w‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ w, Real.exp (Real.pi * ‖x‖ * T) * ‖g w‖ ∂μ := by
      apply integral_mono_ae (integrable_coherent_mul cs hg hT x).norm
        (hg.norm.const_mul _)
      filter_upwards [hT] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_coherent_le cs x w hw) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem continuous_scalar (cs : ComplexStructure V) {μ : Measure V}
    {g : V → ℂ} (hg : Integrable g μ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) : Continuous (scalar cs μ g) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  apply continuousAt_of_dominated (bound := fun w =>
    Real.exp (Real.pi * (‖x₀‖ + 1) * T) * ‖g w‖)
  · exact Eventually.of_forall fun x =>
      (integrable_coherent_mul cs hg hT x).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with x hx
    filter_upwards [hT] with w hw
    have hnx : ‖x‖ ≤ ‖x₀‖ + 1 :=
      norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hx).le
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_coherent_le cs x w hw).trans ?_
    apply Real.exp_le_exp.mpr
    gcongr
  · exact hg.norm.const_mul _
  · exact Eventually.of_forall fun w =>
      (((continuous_coherent cs).comp (continuous_id.prodMk continuous_const)).mul
        continuous_const).continuousAt

theorem continuous_vector {d : ℕ} (cs : ComplexStructure V) {μ : Measure V}
    {g : V → Fin d → ℂ} (hg : ∀ j, Integrable (fun w => g w j) μ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Continuous (vector cs μ g) := by
  exact continuous_pi fun j => continuous_scalar cs (hg j) hT0 hT

omit [BorelSpace V] in
/-- Expansion of the actual pair of coordinate integrals into the input product measure. -/
theorem scalar_product_eq_integral (cs : ComplexStructure V)
    (μ : Measure V) [SigmaFinite μ] (g₁ g₂ : V → ℂ) (x y : V) :
    conj (scalar cs μ g₁ x) * scalar cs μ g₂ y =
      ∫ uw : V × V,
        (conj (coherent cs x uw.1) * coherent cs y uw.2) *
          (conj (g₁ uw.1) * g₂ uw.2) ∂μ.prod μ := by
  rw [scalar, scalar, ← integral_conj, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with uw
  simp only [map_mul]
  ring

end
end SedenionicHopf.BargmannIntegral
