import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
# One normalized shell in the planar restriction argument

The square root in the interpolated cap estimate leaves one half of
the exponential weight and the power R^(-3/2). For the exterior term
the common R² in the exponents cancels exactly.
-/

namespace SedenionicHopf.RestrictNormalization

open scoped Real

private theorem cap {R D P K t : ℝ} (hr : 0 < R) (hd : 0 ≤ D)
    (hp : 0 ≤ P) (hk : 0 ≤ K) (h : P ≤ K * R ^ 6 * Real.exp (-t)) :
    Real.sqrt (640000 * Real.sqrt D / R * P) * Real.exp t * R ^ ((3:ℝ)/2) ≤
      800 * Real.sqrt K * D ^ ((1:ℝ)/4) * Real.exp (t/2) * R ^ 4 := by
  have ha : (R ^ ((3:ℝ)/2)) ^ 2 = R ^ 3 := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast R 3]
    norm_num
  have hb : (D ^ ((1:ℝ)/4)) ^ 2 = Real.sqrt D := by
    rw [← Real.rpow_mul_natCast hd, Real.sqrt_eq_rpow]
    norm_num
  have he : Real.exp (t/2) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add, add_halves]
  have hrad : 0 ≤ 640000 * Real.sqrt D / R * P := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt hrad, Real.sq_sqrt hk, ha, hb, he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.exp_neg]
  field_simp
  ring

/-- Pass from the integrated inequality to the contribution of one annulus
to the weighted spectral moment, before the factor j + 1. -/
theorem bound {c C R I j L l P N M V K H : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : 0 < R) (hj : 0 ≤ j) (hL : 0 ≤ L) (hp : 0 ≤ P) (hn : 0 ≤ N)
    (hV : 0 < V) (hK : 0 ≤ K)
    (hcap : P ≤ K * R ^ 6 * Real.exp (-π*l*(R^2-j))) (hm : M ≤ H * V * R^4)
    (hi : c * R^2 * I ≤ Real.sqrt (640000 * Real.sqrt (1+j+L) / R * P) * (R^2 * N) +
      32 * (C * R^2 * Real.exp (-π*l*(R^2+L)) * M)) :
    Real.exp (π*l*(R^2-j)) / (V*R^4) * I ≤
      (800 * Real.sqrt K / c) * (1+j+L)^((1:ℝ)/4) * Real.exp (π*l*(R^2-j)/2) /
        R^((3:ℝ)/2) * (N / V) + (32 * C * H / c) * Real.exp (-π*l*(j+L)) := by
  let t := π*l*(R^2-j)
  let A := Real.exp t / (V*R^4) / (c*R^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have he : Real.exp (-π*l*(j+L)) = Real.exp t * Real.exp (-π*l*(R^2+L)) := by
    rw [← Real.exp_add]
    congr 1
    unfold t
    ring
  have ht : P ≤ K * R ^ 6 * Real.exp (-t) := by
    simpa only [t, neg_mul] using hcap
  have h := cap hr (by positivity : 0 ≤ 1+j+L) hp hK ht
  rw [show Real.exp (π*l*(R^2-j)) / (V*R^4) * I = A * (c*R^2 * I) by
    unfold A t
    field_simp
    ring]
  refine (mul_le_mul_of_nonneg_left hi hA).trans ?_
  rw [mul_add]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ N / (c * V * R^4 * R^((3:ℝ)/2)))
    convert hh using 1 <;> dsimp only [A, t] <;> field_simp <;> ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) hA).trans_eq ?_
    rw [he]
    unfold A
    field_simp
    ring

end SedenionicHopf.RestrictNormalization
