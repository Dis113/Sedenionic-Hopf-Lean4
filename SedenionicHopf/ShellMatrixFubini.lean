import SedenionicHopf.Chapter20GaussianCorrelation

/-!
# Integrating the tested correlation

For the Gaussian shifted by Jξ/λ, absolute integrability follows
from the L¹ norm of the test and the squared L² norm of D.
-/

namespace SedenionicHopf.ShellMatrixFubini

open MeasureTheory GaussianCorrelationConsequences
open scoped Real

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {lam : ℝ} {D : V → ℂ}

private def kernel (cs : ComplexStructure V) (lam : ℝ) (h ξ : V) : ℝ :=
  Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem bounded (cs : ComplexStructure V) (hlam : 0 < lam) (h ξ : V) :
    ‖kernel cs lam h ξ‖ ≤ 1 := by
  rw [kernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hlam.le) (sq_nonneg _)

private theorem integrable_pair (cs : ComplexStructure V) (hlam : 0 < lam)
    (hD : Integrable (fun ξ => ‖D ξ‖ ^ 2)) (φ : SchwartzMap V ℂ) :
    Integrable (fun p : V × V => (φ p.1).re * (‖D p.2‖ ^ 2 * kernel cs lam p.1 p.2))
      (volume.prod volume) := by
  have hc : Continuous (fun p : V × V => kernel cs lam p.1 p.2) := by
    unfold kernel
    have hj := cs.J.continuous
    fun_prop
  have hp : Integrable (fun h => (φ h).re) := φ.integrable.re
  have h := (hp.mul_prod hD).bdd_mul hc.aestronglyMeasurable
    ⟨1, fun p => bounded cs hlam p.1 p.2⟩
  apply h.congr
  filter_upwards with p
  ring

private theorem inner (cs : ComplexStructure V) (hlam : 0 < lam)
    (φ : SchwartzMap V ℂ) (D : V → ℂ) (ξ : V) :
    (∫ h, (φ h).re * (‖D ξ‖ ^ 2 * kernel cs lam h ξ)) =
      (∫ h, φ h * (kernel cs lam h ξ : ℂ)).re * ‖D ξ‖ ^ 2 := by
  have hc : Continuous (fun h => (kernel cs lam h ξ : ℂ)) := by
    unfold kernel
    fun_prop
  have hi : Integrable (fun h => φ h * (kernel cs lam h ξ : ℂ)) := by
    have hbound (h : V) : ‖(kernel cs lam h ξ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      exact bounded cs hlam _ _
    have hp : Integrable (φ : V → ℂ) := φ.integrable
    exact (hp.bdd_mul hc.aestronglyMeasurable ⟨1,hbound⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have he : (∫ h, φ h * (kernel cs lam h ξ : ℂ)).re =
      ∫ h, (φ h * (kernel cs lam h ξ : ℂ)).re := (integral_re hi).symm
  rw [he, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem integrable_rhs (cs : ComplexStructure V) (hlam : 0 < lam)
    (hD : Integrable (fun ξ => ‖D ξ‖ ^ 2)) (φ : SchwartzMap V ℂ) :
    Integrable (fun ξ => (∫ h, φ h *
      (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)).re * ‖D ξ‖ ^ 2) := by
  apply (integrable_pair cs hlam hD φ).integral_prod_right.congr
  filter_upwards with ξ
  exact inner cs hlam φ D ξ

theorem interchange (cs : ComplexStructure V) (hlam : 0 < lam)
    (hD : Integrable (fun ξ => ‖D ξ‖ ^ 2)) (φ : SchwartzMap V ℂ) :
    (∫ h, (φ h).re * ∫ ξ, ‖D ξ‖ ^ 2 *
      Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2)) =
      ∫ ξ, (∫ h, φ h *
        (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)).re * ‖D ξ‖ ^ 2 := by
  have he := integral_integral_swap
    (f := fun h ξ => (φ h).re * (‖D ξ‖ ^ 2 * kernel cs lam h ξ)) (integrable_pair cs hlam hD φ)
  simp_rw [inner cs hlam φ D, integral_const_mul] at he
  exact he

end
end SedenionicHopf.ShellMatrixFubini
