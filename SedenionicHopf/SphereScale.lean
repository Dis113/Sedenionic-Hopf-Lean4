import SedenionicHopf.Chapter20SphereTree
import SedenionicHopf.SphereWindow

/-!
# Summing the integrated tree bounds for Theorem 20.19

The root has no scale factor. Each level has the square root of its
crossing multiplicity. The resulting geometric sum costs just R^(n-1).
-/

namespace SedenionicHopf.SphereScale

open SphereWindow SphereTree Finset

noncomputable section

def weight (n j : ℕ) : ℝ := SphereLevel.cost n * (1 / mesh j)^(2*n-2)

theorem weight_nonneg (n j : ℕ) : 0 ≤ weight n j :=
  mul_nonneg (SphereLevel.cost_nonneg n) (by have := mesh_pos j; positivity)

def estimate (n L : ℕ) (C A X U : ℝ) : ℝ :=
  C * A * (mass n * (Real.sqrt X * Real.sqrt U) +
    ∑ j ∈ range L, 2 * (Real.sqrt (mass n * U) *
      Real.sqrt (weight n j * (2 * (mass n * X)))))

/-- This factor depends only on the dimension, the cutoff and the
two uniform packet constants. -/
def coeff (n : ℕ) (C P B : ℝ) : ℝ :=
  C * mass n * Real.sqrt (P * B) *
    (1 + 2 * Real.sqrt (2 * SphereLevel.cost n) * (2 * ((2*n : ℕ) : ℝ))^(n-1))

variable {n L : ℕ} {C P B V A X U R ε : ℝ}

theorem coeff_nonneg (n : ℕ) (hC : 0 ≤ C) (P B : ℝ) : 0 ≤ coeff n C P B := by
  have := mass_nonneg n
  unfold coeff
  positivity

private theorem power (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x^(2*n-2)) = x^(n-1) := by
  rw [show 2*n-2 = (n-1)*2 by omega, pow_mul, Real.sqrt_sq (by positivity)]

private theorem level (n j : ℕ) (hX : 0 ≤ X) (hU : 0 ≤ U) :
    2 * (Real.sqrt (mass n * U) * Real.sqrt (weight n j * (2 * (mass n * X)))) =
      mass n * (Real.sqrt X * Real.sqrt U) *
        (2 * Real.sqrt (2 * SphereLevel.cost n)) * (1 / mesh j)^(n-1) := by
  have hm := mass_nonneg n
  have hc := SphereLevel.cost_nonneg n
  have hp := mesh_pos j
  rw [← Real.sqrt_mul (by positivity),
    show mass n * U * (weight n j * (2 * (mass n * X))) =
      (mass n)^2 * (X * U) * (2 * SphereLevel.cost n) * (1 / mesh j)^(2*n-2)
      by unfold weight; ring,
    Real.sqrt_mul (by positivity), power n (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm,
    Real.sqrt_mul hX]
  ring

private theorem normalize (hP : 0 ≤ P) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hA : 0 < A) (hε : 0 ≤ ε) :
    A * (Real.sqrt (V * ε / A) * Real.sqrt (P * (B * V))) =
      Real.sqrt (P * B) * V * Real.sqrt (A * ε) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hA.le, ← Real.sqrt_mul (sq_nonneg _)]
  rw [Real.sqrt_sq hA.le]
  rw [show A^2 * (V * ε / A * (P * (B * V))) = P * B * V^2 * (A * ε) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hV]

/-- Normalized packet energy and L¹ mass give the damped pairing rate.
The statement also covers ε = 0 and V = 0. -/
theorem bound (hC : 0 ≤ C) (hP : 0 ≤ P) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 ≤ ε)
    (hw : (∑ j ∈ range L, (1 / mesh j)^(n-1)) ≤ (2 * ((2*n : ℕ) : ℝ) * R)^(n-1)) :
    estimate n L C A (V * ε / A) (P * (B * V)) ≤
      coeff n C P B * V * Real.sqrt (R^(2*n-2) * A * ε) := by
  have hm := mass_nonneg n
  have hr := zero_le_one.trans hR
  have h1 : 1 ≤ R^(n-1) := one_le_pow₀ hR
  have h2 : (1:ℝ) + 2 * Real.sqrt (2 * SphereLevel.cost n) *
      (∑ j ∈ range L, (1 / mesh j)^(n-1)) ≤
      (1 + 2 * Real.sqrt (2 * SphereLevel.cost n) *
        (2 * ((2*n : ℕ) : ℝ))^(n-1)) * R^(n-1) := by
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq ?_
    rw [mul_pow]
    ring
  unfold estimate
  simp_rw [level n _ (show 0 ≤ V * ε / A by positivity) (show 0 ≤ P * (B * V) by positivity)]
  rw [← Finset.mul_sum]
  have ht := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ C * mass n * (A * (Real.sqrt (V * ε / A) * Real.sqrt (P * (B * V)))) by positivity)
  refine (le_of_eq (by ring : _ = C * mass n *
    (A * (Real.sqrt (V * ε / A) * Real.sqrt (P * (B * V)))) *
    (1 + 2 * Real.sqrt (2 * SphereLevel.cost n) * (∑ j ∈ range L, (1 / mesh j)^(n-1))))).trans
      (ht.trans_eq ?_)
  rw [normalize hP hB hV hA hε, mul_assoc (R^(2*n-2)), Real.sqrt_mul (by positivity : 0 ≤ R^(2*n-2)), power n hr]
  unfold coeff
  ring

end
end SedenionicHopf.SphereScale
