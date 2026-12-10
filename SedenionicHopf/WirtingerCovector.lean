import SedenionicHopf.ControlledHolomorphicGauge
import SedenionicHopf.CauchyProjectionError
import Mathlib.Analysis.NormedSpace.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The actual complex covector of a real potential

The complex covector is half the canonical complexification of the real
Fréchet derivative. Its real part recovers the real derivative exactly.
Consequently, a norm approximation of this covector gives the derivative
defect used by the radial holomorphic gauge construction.
-/

namespace SedenionicHopf.WirtingerCovector

open Complex Metric Set

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private def complexify : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun L : V →L[ℝ] ℝ => (L.extendTo𝕜' : V →L[ℂ] ℂ)
      map_add' := by
        intro L M
        ext w
        simp only [ContinuousLinearMap.extendTo𝕜'_apply,
          ContinuousLinearMap.add_apply, RCLike.ofReal_add]
        ring
      map_smul' := by
        intro c L
        ext w
        change ((c * L w : ℝ) : ℂ) - I * ((c * L (I • w) : ℝ) : ℂ) =
          c • ((L w : ℂ) - I * (L (I • w) : ℂ))
        simp only [Complex.ofReal_mul, Complex.real_smul]
        ring }
    1 (by intro L; simp)

/-- Half the canonical complexification of a real continuous covector. -/
def wirtingerLinear : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℂ] ℂ) :=
  (1 / 2 : ℝ) • complexify

/-- Evaluation uses the actual real covector in the directions `w` and `I • w`. -/
theorem wirtingerLinear_apply (L : V →L[ℝ] ℝ) (w : V) :
    wirtingerLinear L w = ((L w : ℂ) - I * (L (I • w) : ℂ)) / 2 := by
  simp [wirtingerLinear, complexify, ContinuousLinearMap.extendTo𝕜'_apply,
    Complex.real_smul, div_eq_mul_inv]
  ring

/-- The operator norm of the complex covector is exactly half the real norm. -/
theorem norm_wirtingerLinear_apply (L : V →L[ℝ] ℝ) :
    ‖wirtingerLinear L‖ = (1 / 2 : ℝ) * ‖L‖ := by
  change ‖(1 / 2 : ℝ) • (L.extendTo𝕜' : V →L[ℂ] ℂ)‖ = _
  have hn := ContinuousLinearMap.norm_extendTo𝕜' (𝕜 := ℂ) L
  rw [norm_smul (1 / 2 : ℝ) (L.extendTo𝕜' : V →L[ℂ] ℂ), hn]
  norm_num

/-- Recover the real covector from twice the real part of its complexification. -/
theorem two_re_wirtingerLinear_apply (L : V →L[ℝ] ℝ) (w : V) :
    2 * (wirtingerLinear L w).re = L w := by
  rw [wirtingerLinear_apply]
  simp [Complex.div_re, Complex.normSq]
  ring

/-- The actual `(1,0)` covector of a real potential. -/
def covector (v : V → ℝ) (x : V) : V →L[ℂ] ℂ :=
  wirtingerLinear (fderiv ℝ v x)

theorem covector_apply (v : V → ℝ) (x w : V) :
    covector v x w =
      ((fderiv ℝ v x w : ℂ) - I * (fderiv ℝ v x (I • w) : ℂ)) / 2 :=
  wirtingerLinear_apply _ _

theorem fderiv_eq_two_re_covector (v : V → ℝ) (x w : V) :
    fderiv ℝ v x w = 2 * (covector v x w).re :=
  (two_re_wirtingerLinear_apply _ _).symm

/-- Real `C²` regularity gives the actual derivative of the covector field. -/
theorem hasFDerivAt_covector {v : V → ℝ} {x : V} (hv : ContDiffAt ℝ 2 v x) :
    HasFDerivAt (covector v)
      (wirtingerLinear.comp (fderiv ℝ (fderiv ℝ v) x)) x := by
  exact wirtingerLinear.hasFDerivAt.comp x
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt

/-- The actual complex covector field is real `C¹` on the same open domain. -/
theorem contDiffOn_covector {v : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) : ContDiffOn ℝ 1 (covector v) U :=
  wirtingerLinear.contDiff.comp_contDiffOn
    (hv.fderiv_of_isOpen hU (by norm_num))

/-- A norm approximation of the covector gives the real derivative defect,
with the explicit factor two required by the gauge normalization. -/
theorem abs_fderiv_sub_two_re_le {v : V → ℝ} {x : V} {g : V →L[ℂ] ℂ} {M : ℝ}
    (h : ‖covector v x - g‖ ≤ M) (w : V) :
    |fderiv ℝ v x w - 2 * (g w).re| ≤ (2 * M) * ‖w‖ := by
  have hr : |((covector v x - g) w).re| ≤ M * ‖w‖ :=
    (Complex.abs_re_le_norm _).trans
      (((covector v x - g).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg w)))
  calc
    |fderiv ℝ v x w - 2 * (g w).re| =
        2 * |((covector v x - g) w).re| := by
      rw [fderiv_eq_two_re_covector]
      simp only [ContinuousLinearMap.sub_apply, Complex.sub_re]
      rw [← mul_sub, abs_mul]
      norm_num
    _ ≤ 2 * (M * ‖w‖) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = _ := by ring

end
end SedenionicHopf.WirtingerCovector
