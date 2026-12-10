import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic

/-!
# Holomorphic changes of homogeneous gauge

The gauge is the actual multiplication `exp (-a / 2 - H) • F`.  Its norm,
logarithmic norm, nonvanishing, and projective class are proved from this
formula. The target may be any normed complex vector space; choosing a
complex Euclidean space gives the homogeneous-coordinate norm in Section 20.
-/

namespace SedenionicHopf.HolomorphicGauge

noncomputable section

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The explicit homogeneous gauge that removes `a + 2 re H` from the
logarithmic squared norm. -/
def gauge (a : ℝ) (H : V → ℂ) (F : V → E) (z : V) : E :=
  Complex.exp (-(a : ℂ) / 2 - H z) • F z

/-- Multiplication by the exponential does not create or remove a zero. -/
@[simp]
theorem gauge_eq_zero_iff (a : ℝ) (H : V → ℂ) (F : V → E) (z : V) :
    gauge a H F z = 0 ↔ F z = 0 := by
  simp [gauge, Complex.exp_ne_zero]

theorem gauge_ne_zero (a : ℝ) (H : V → ℂ) {F : V → E} {z : V}
    (hF : F z ≠ 0) : gauge a H F z ≠ 0 := by
  exact mt (gauge_eq_zero_iff a H F z).mp hF

/-- The norm factor of the literal complex exponential gauge. -/
theorem norm_gauge (a : ℝ) (H : V → ℂ) (F : V → E) (z : V) :
    ‖gauge a H F z‖ = Real.exp (-a / 2 - (H z).re) * ‖F z‖ := by
  simp [gauge, norm_smul, Complex.norm_exp]

/-- The squared norm is multiplied by `exp (-a - 2 re H)`. -/
theorem norm_sq_gauge (a : ℝ) (H : V → ℂ) (F : V → E) (z : V) :
    ‖gauge a H F z‖ ^ 2 = Real.exp (-a - 2 * (H z).re) * ‖F z‖ ^ 2 := by
  rw [norm_gauge, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- The logarithmic squared norm changes by exactly `-a - 2 re H`. -/
theorem log_norm_sq_gauge (a : ℝ) (H : V → ℂ) {F : V → E} {z : V}
    (hF : F z ≠ 0) :
    Real.log (‖gauge a H F z‖ ^ 2) = Real.log (‖F z‖ ^ 2) - a - 2 * (H z).re := by
  rw [norm_sq_gauge, Real.log_mul (Real.exp_ne_zero _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)), Real.log_exp]
  ring

/-- The gauge represents exactly the same point of the actual projectivization. -/
theorem projectivization_gauge (a : ℝ) (H : V → ℂ) {F : V → E} {z : V}
    (hF : F z ≠ 0) :
    Projectivization.mk ℂ (gauge a H F z) (gauge_ne_zero a H hF) =
      Projectivization.mk ℂ (F z) hF := by
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  exact ⟨Units.mk0 (Complex.exp (-(a : ℂ) / 2 - H z)) (Complex.exp_ne_zero _), rfl⟩

/-- A pointwise potential error becomes the same error after the explicit gauge. -/
theorem abs_log_norm_sq_gauge_sub_le (a : ℝ) (H : V → ℂ) {F : V → E} {z : V}
    (hF : F z ≠ 0) {q ε : ℝ}
    (herror : |Real.log (‖F z‖ ^ 2) - q - a - 2 * (H z).re| ≤ ε) :
    |Real.log (‖gauge a H F z‖ ^ 2) - q| ≤ ε := by
  rw [log_norm_sq_gauge a H hF]
  convert herror using 1
  congr 1
  ring

section Holomorphic

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The literal gauge is holomorphic wherever both input functions are holomorphic.
This also holds for arbitrary source sets, without an additional openness hypothesis. -/
theorem differentiableOn_gauge (a : ℝ) {H : V → ℂ} {F : V → E} {U : Set V}
    (hH : DifferentiableOn ℂ H U) (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (gauge a H F) U :=
  ((hH.const_sub (-(a : ℂ) / 2)).cexp).smul hF

end Holomorphic

section NormedSource

variable [NormedAddCommGroup V]

/-- Pointwise flat-potential control and preservation of the projective point,
with the Euclidean quadratic potential used in Section 20. -/
theorem gauge_bound_and_projectivization (a : ℝ) (H : V → ℂ)
    {F : V → E} {z : V} (hF : F z ≠ 0) {ε : ℝ}
    (herror : |Real.log (‖F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2 - a - 2 * (H z).re| ≤ ε) :
    |Real.log (‖gauge a H F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ ε ∧
      Projectivization.mk ℂ (gauge a H F z) (gauge_ne_zero a H hF) =
        Projectivization.mk ℂ (F z) hF :=
  ⟨abs_log_norm_sq_gauge_sub_le a H hF herror, projectivization_gauge a H hF⟩

end NormedSource
end
end SedenionicHopf.HolomorphicGauge
