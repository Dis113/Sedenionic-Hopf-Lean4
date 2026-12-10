import SedenionicHopf.UniformProjectiveChart

namespace SedenionicHopf.UniformProjectiveChart

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The horizontal component of a homogeneous derivative. -/
def horizontal (v w : E) : E := w - vectorProjection v w

/-- The horizontal component is orthogonal to the homogeneous vector. -/
theorem inner_horizontal (v w : E) (hv : v ≠ 0) :
    @inner ℂ E _ v (horizontal v w) = 0 := by
  have hN : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  have hself : @inner ℂ E _ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [horizontal, vectorProjection_apply, inner_sub_right, inner_smul_right,
    hself]
  rw [div_mul_cancel₀ _ hN, sub_self]

/-- Pythagoras identifies the horizontal norm with the exact Gram determinant. -/
theorem horizontal_gram (v w : E) (hv : v ≠ 0) :
    ‖horizontal v w‖ ^ 2 * ‖v‖ ^ 2 =
      ‖w‖ ^ 2 * ‖v‖ ^ 2 - ‖@inner ℂ E _ v w‖ ^ 2 := by
  have hV : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hp : ‖vectorProjection v w‖ ^ 2 * ‖v‖ ^ 2 =
      ‖@inner ℂ E _ v w‖ ^ 2 := by
    rw [vectorProjection_apply, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖v‖)]
    field_simp
    ring
  have ho : @inner ℂ E _ (vectorProjection v w) (horizontal v w) = 0 := by
    rw [vectorProjection_apply, inner_smul_left, inner_horizontal v w hv, mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (vectorProjection v w) (horizontal v w) ho
  have heq : vectorProjection v w + horizontal v w = w := by simp [horizontal]
  rw [heq] at hpy
  nlinarith [sq_nonneg ‖v‖]

/-- The differential formula after cancellation of the vertical homogeneous component. -/
def projectionDifferential (v w e : E) : E :=
  (@inner ℂ E _ (horizontal v w) e / (‖v‖ ^ 2 : ℝ)) • v +
    (@inner ℂ E _ v e / (‖v‖ ^ 2 : ℝ)) • horizontal v w

/-- A dimension-independent bound for the horizontal differential formula. -/
theorem norm_projectionDifferential_le (v w e : E) (hv : v ≠ 0) :
    ‖projectionDifferential v w e‖ ≤ 2 * (‖horizontal v w‖ / ‖v‖) * ‖e‖ := by
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hN : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hV
  unfold projectionDifferential
  calc
    ‖(@inner ℂ E _ (horizontal v w) e / (‖v‖ ^ 2 : ℝ)) • v +
        (@inner ℂ E _ v e / (‖v‖ ^ 2 : ℝ)) • horizontal v w‖ ≤
      ‖(@inner ℂ E _ (horizontal v w) e / (‖v‖ ^ 2 : ℝ)) • v‖ +
        ‖(@inner ℂ E _ v e / (‖v‖ ^ 2 : ℝ)) • horizontal v w‖ := norm_add_le _ _
    _ = ‖@inner ℂ E _ (horizontal v w) e‖ / (‖v‖ ^ 2) * ‖v‖ +
        ‖@inner ℂ E _ v e‖ / (‖v‖ ^ 2) * ‖horizontal v w‖ := by
      simp only [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    _ ≤ (‖horizontal v w‖ * ‖e‖) / (‖v‖ ^ 2) * ‖v‖ +
        (‖v‖ * ‖e‖) / (‖v‖ ^ 2) * ‖horizontal v w‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) _ _) hN.le) hV.le)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) _ _) hN.le)
          (norm_nonneg _))
    _ = 2 * (‖horizontal v w‖ / ‖v‖) * ‖e‖ := by field_simp; ring

private theorem inner_self_cast (v : E) :
    @inner ℂ E _ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem projectionDifferential_eq_raw (v w e : E) (hv : v ≠ 0) :
    projectionDifferential v w e =
      (@inner ℂ E _ v e / @inner ℂ E _ v v) • w +
        ((@inner ℂ E _ w e * @inner ℂ E _ v v -
          @inner ℂ E _ v e * (@inner ℂ E _ v w + @inner ℂ E _ w v)) /
          (@inner ℂ E _ v v) ^ 2) • v := by
  have hN : @inner ℂ E _ v v ≠ 0 := inner_self_ne_zero.mpr hv
  simp only [projectionDifferential, horizontal, vectorProjection_apply,
    ← inner_self_cast, inner_sub_left, inner_smul_left, map_div₀, inner_conj_symm,
    smul_sub, smul_smul]
  have hc : (@inner ℂ E _ w e -
        @inner ℂ E _ w v / @inner ℂ E _ v v * @inner ℂ E _ v e) /
        @inner ℂ E _ v v -
        (@inner ℂ E _ v e / @inner ℂ E _ v v) *
        (@inner ℂ E _ v w / @inner ℂ E _ v v) =
      (@inner ℂ E _ w e * @inner ℂ E _ v v -
        @inner ℂ E _ v e * (@inner ℂ E _ v w + @inner ℂ E _ w v)) /
        (@inner ℂ E _ v v) ^ 2 := by
    field_simp [hN]
    ring
  rw [← hc]
  module

section Derivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

private theorem fderiv_complex_quotient_apply {a b : V → ℂ} {x : V}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h0 : b x ≠ 0) (u : V) :
    fderiv ℝ (fun y => a y / b y) x u =
      (fderiv ℝ a x u * b x - a x * fderiv ℝ b x u) / (b x) ^ 2 := by
  have hi := ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).comp x hb.hasFDerivAt
  have hd := ha.hasFDerivAt.mul hi
  dsimp only [Function.comp_def] at hd
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  field_simp
  ring

/-- A nonzero differentiable homogeneous vector gives a differentiable
projection section in the actual real calculus. -/
theorem differentiableAt_vectorProjection_apply {F : V → E} {x : V}
    (hF : DifferentiableAt ℝ F x) (h0 : F x ≠ 0) (e : E) :
    DifferentiableAt ℝ (fun y => vectorProjection (F y) e) x := by
  simp_rw [vectorProjection_apply, ← inner_self_cast, div_eq_mul_inv]
  exact ((hF.inner ℂ (differentiableAt_const e)).mul
    ((hF.inner ℂ hF).inv (inner_self_ne_zero.mpr h0))).smul hF

/-- The horizontal formula is the actual real derivative of the projected
section of an arbitrary differentiable nonzero homogeneous vector. -/
theorem fderiv_vectorProjection_apply {F : V → E} {x : V}
    (hF : DifferentiableAt ℝ F x) (h0 : F x ≠ 0) (e : E) (u : V) :
    fderiv ℝ (fun y => vectorProjection (F y) e) x u =
      projectionDifferential (F x) (fderiv ℝ F x u) e := by
  let a : V → ℂ := fun y => @inner ℂ E _ (F y) e
  let b : V → ℂ := fun y => @inner ℂ E _ (F y) (F y)
  have ha : DifferentiableAt ℝ a x := hF.inner ℂ (differentiableAt_const e)
  have hb : DifferentiableAt ℝ b x := hF.inner ℂ hF
  have hb0 : b x ≠ 0 := inner_self_ne_zero.mpr h0
  have hq : DifferentiableAt ℝ (fun y => a y / b y) x := by
    simpa only [div_eq_mul_inv] using ha.mul (hb.inv hb0)
  have heq : (fun y => vectorProjection (F y) e) =
      (fun y => (a y / b y) • F y) := by
    funext y
    simp only [vectorProjection_apply, a, b, inner_self_cast]
  rw [heq, (hq.hasFDerivAt.smul hF.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [fderiv_complex_quotient_apply ha hb hb0]
  rw [fderiv_inner_apply ℂ hF (differentiableAt_const e), fderiv_inner_apply ℂ hF hF]
  simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_right, zero_add]
  exact (projectionDifferential_eq_raw (F x) (fderiv ℝ F x u) e h0).symm

end Derivative

section Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The horizontal norm is controlled by the actual directional metric,
uniformly in the target dimension. -/
theorem horizontal_div_norm_le_of_metric {F : V → E} {x u : V}
    (h0 : F x ≠ 0)
    (hmetric : DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2) :
    ‖horizontal (F x) (fderiv ℂ F x u)‖ / ‖F x‖ ≤ Real.sqrt Real.pi * ‖u‖ := by
  have hv : 0 < ‖F x‖ := norm_pos_iff.mpr h0
  have hmetric_eq : DirectionalFubiniStudy.directionalMetric F x u =
      ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 / (Real.pi * ‖F x‖ ^ 2) := by
    unfold DirectionalFubiniStudy.directionalMetric
    rw [← horizontal_gram (F x) (fderiv ℂ F x u) h0]
    field_simp
    ring
  rw [hmetric_eq] at hmetric
  have hs : ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 ≤
      ‖u‖ ^ 2 * (Real.pi * ‖F x‖ ^ 2) :=
    (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hv))).mp hmetric
  have hsqrt := Real.sq_sqrt Real.pi_pos.le
  have hsq : ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 ≤
      (Real.sqrt Real.pi * ‖u‖ * ‖F x‖) ^ 2 := by
    calc
      ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 ≤
          ‖u‖ ^ 2 * (Real.pi * ‖F x‖ ^ 2) := hs
      _ = (Real.sqrt Real.pi * ‖u‖ * ‖F x‖) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt]
        ring
  apply (div_le_iff₀ hv).mpr
  nlinarith [norm_nonneg (horizontal (F x) (fderiv ℂ F x u)),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg Real.pi) (norm_nonneg u)) hv.le]

/-- Contractivity of the actual Fubini--Study metric controls the complete
projection differential by a constant independent of the target dimension. -/
theorem norm_projectionDifferential_le_of_metric {F : V → E} {x u : V}
    (h0 : F x ≠ 0)
    (hmetric : DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2) (e : E) :
    ‖projectionDifferential (F x) (fderiv ℂ F x u) e‖ ≤
      (2 * Real.sqrt Real.pi) * ‖u‖ * ‖e‖ := by
  calc
    ‖projectionDifferential (F x) (fderiv ℂ F x u) e‖ ≤
        2 * (‖horizontal (F x) (fderiv ℂ F x u)‖ / ‖F x‖) * ‖e‖ :=
      norm_projectionDifferential_le _ _ _ h0
    _ ≤ 2 * (Real.sqrt Real.pi * ‖u‖) * ‖e‖ := by
      gcongr
      exact horizontal_div_norm_le_of_metric h0 hmetric
    _ = (2 * Real.sqrt Real.pi) * ‖u‖ * ‖e‖ := by ring

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The metric bound applies to the actual derivative of a projection section. -/
theorem norm_fderiv_vectorProjection_apply_le {F : V → E} {x u : V}
    (hF : DifferentiableAt ℂ F x) (h0 : F x ≠ 0)
    (hmetric : DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2) (e : E) :
    ‖fderiv ℝ (fun y => vectorProjection (F y) e) x u‖ ≤
      (2 * Real.sqrt Real.pi) * ‖u‖ * ‖e‖ := by
  rw [fderiv_vectorProjection_apply (hF.restrictScalars ℝ) h0,
    hF.fderiv_restrictScalars ℝ]
  exact norm_projectionDifferential_le_of_metric h0 hmetric e

end Metric

end
end SedenionicHopf.UniformProjectiveChart
