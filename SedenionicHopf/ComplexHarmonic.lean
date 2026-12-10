import SedenionicHopf.HolomorphicRadialGauge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Real harmonic potentials and their actual Wirtinger derivative

The Laplacian is the trace of the real second Fréchet derivative, in the
directions `1` and `I`.  The Wirtinger derivative is constructed from the
real first derivative.  These definitions do not posit a holomorphic
potential or a harmonic conjugate.
-/

namespace SedenionicHopf.ComplexHarmonic

open Complex

noncomputable section

/-- The literal real Laplacian on the complex plane. -/
def laplacian (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ v) z 1 1 + fderiv ℝ (fderiv ℝ v) z I I

/-- The complex Wirtinger derivative of a real function. -/
def wirtinger (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ v z 1 : ℂ) - I * (fderiv ℝ v z I : ℂ)) / 2

/-- Expansion of a real linear functional in the two actual coordinate directions. -/
theorem real_linear_apply (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L w = w.re * L 1 + w.im * L I := by
  have hw : w = w.re • (1 : ℂ) + w.im • I := by
    simp [Complex.real_smul, Complex.re_add_im]
  calc
    L w = L (w.re • (1 : ℂ) + w.im • I) := congrArg L hw
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The real differential is twice the real part of the Wirtinger differential. -/
theorem fderiv_eq_two_re_wirtinger (v : ℂ → ℝ) (z w : ℂ) :
    fderiv ℝ v z w = 2 * (wirtinger v z * w).re := by
  rw [real_linear_apply]
  simp [wirtinger, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq]
  ring

/-- Harmonicity makes the actual Wirtinger derivative holomorphic. -/
theorem hasDerivAt_wirtinger {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (hlap : laplacian v z = 0) :
    HasDerivAt (wirtinger v)
      (((fderiv ℝ (fderiv ℝ v) z 1 1 : ℝ) : ℂ) / 2 -
        I * ((fderiv ℝ (fderiv ℝ v) z 1 I : ℝ) : ℂ) / 2) z := by
  let D := fderiv ℝ (fderiv ℝ v) z
  let q : ℂ := (D 1 1 : ℂ) / 2 - I * (D 1 I : ℂ) / 2
  have hD : HasFDerivAt (fderiv ℝ v) D z :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hx : HasFDerivAt (fun w => fderiv ℝ v w 1) (D.flip 1) z := by
    simpa using hD.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hy : HasFDerivAt (fun w => fderiv ℝ v w I) (D.flip I) z := by
    simpa using hD.clm_apply (hasFDerivAt_const I z)
  have hxc := Complex.ofRealCLM.hasFDerivAt.comp z hx
  have hyc := Complex.ofRealCLM.hasFDerivAt.comp z hy
  have hr := (hxc.sub (hyc.const_mul I)).mul_const ((2 : ℂ)⁻¹)
  have hsym : D I 1 = D 1 I := hv.isSymmSndFDerivAt (by norm_num) I 1
  have htrace : D 1 1 + D I I = 0 := hlap
  have hyy : D I I = -D 1 1 := by linarith
  have hr' : HasFDerivAt (wirtinger v) (q • (1 : ℂ →L[ℝ] ℂ)) z := by
    convert hr using 1
    ext w
    have hxw := real_linear_apply (D.flip 1) w
    have hyw := real_linear_apply (D.flip I) w
    simp only [ContinuousLinearMap.flip_apply] at hxw hyw
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [hxw, hyw, hsym, hyy]
    apply Complex.ext <;>
      simp [q, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq] <;>
      ring
  apply hasFDerivAt_of_restrictScalars (𝕜 := ℝ) hr'
  ext w
  simp [q, D, smul_eq_mul, mul_comm]

/-- On an open set, a real `C²` harmonic potential has a holomorphic Wirtinger derivative. -/
theorem differentiableOn_wirtinger {v : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) (hlap : ∀ z ∈ U, laplacian v z = 0) :
    DifferentiableOn ℂ (wirtinger v) U := by
  intro z hz
  exact (hasDerivAt_wirtinger ((hv z hz).contDiffAt (hU.mem_nhds hz))
    (hlap z hz)).differentiableAt.differentiableWithinAt

/-- A specified harmonic potential: integrate its actual Wirtinger derivative radially. -/
def harmonicPrimitive (v : ℂ → ℝ) : ℂ → ℂ :=
  HolomorphicRadialGauge.scalarRadialIntegral (wirtinger v)

@[simp]
theorem harmonicPrimitive_zero (v : ℂ → ℝ) : harmonicPrimitive v 0 = 0 := by
  simp [harmonicPrimitive, HolomorphicRadialGauge.scalarRadialIntegral]

/-- The constructed primitive is holomorphic, with no supplied harmonic conjugate. -/
theorem differentiableOn_harmonicPrimitive {v : ℂ → ℝ} {R : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hlap : ∀ z ∈ Metric.ball 0 R, laplacian v z = 0) :
    DifferentiableOn ℂ (harmonicPrimitive v) (Metric.ball 0 R) :=
  HolomorphicRadialGauge.differentiableOn_scalarRadialIntegral
    (differentiableOn_wirtinger Metric.isOpen_ball hv hlap)

/-- Actual recovery of a real harmonic function as a real part on the disk. -/
theorem eq_re_harmonicPrimitive {v : ℂ → ℝ} {R : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hlap : ∀ z ∈ Metric.ball 0 R, laplacian v z = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    v z = v 0 + 2 * (harmonicPrimitive v z).re := by
  exact HolomorphicRadialGauge.eq_re_scalarRadialIntegral
    (hv.of_le (by norm_num))
    (differentiableOn_wirtinger Metric.isOpen_ball hv hlap).continuousOn
    (fun x _ w => fderiv_eq_two_re_wirtinger v x w) hz

/-- Every real `C²` harmonic potential on a disk has a constructed holomorphic real-part lift. -/
theorem exists_holomorphic_potential {v : ℂ → ℝ} {R : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hlap : ∀ z ∈ Metric.ball 0 R, laplacian v z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧ H 0 = 0 ∧
      ∀ z ∈ Metric.ball 0 R, v z = v 0 + 2 * (H z).re :=
  ⟨harmonicPrimitive v, differentiableOn_harmonicPrimitive hv hlap,
    harmonicPrimitive_zero v, fun _ hz => eq_re_harmonicPrimitive hv hlap hz⟩

end
end SedenionicHopf.ComplexHarmonic
