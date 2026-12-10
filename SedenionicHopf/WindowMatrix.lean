import SedenionicHopf.WindowNorm

/-!
# Reconstruction of the Hilbert–Schmidt multiplier

Contract the entrywise inequalities with the absolute values of the
rank-one symbol. Cauchy–Schwarz costs exactly one on the matrix term.
Only the commutator pays a dimension-dependent factor.
-/

namespace SedenionicHopf.WindowMatrix

open EuclideanWirtinger
open scoped Real

noncomputable section

variable {n : ℕ}

private theorem contract {ι : Type} [Fintype ι] {p h : ι → ℝ} {c e : ℝ}
    (hp : ∀ i, 0 ≤ p i) (he : 0 ≤ e) (hl : ∀ i, c * p i ≤ h i + e) :
    c * Real.sqrt (∑ i, p i ^ 2) ≤
      Real.sqrt (∑ i, h i ^ 2) + Real.sqrt (Fintype.card ι : ℝ) * e := by
  let s := Real.sqrt (∑ i, p i ^ 2)
  by_cases h0 : s = 0
  · change c * s ≤ _
    rw [h0, mul_zero]
    positivity
  have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  apply le_of_mul_le_mul_left _ hs
  have hs' : s ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt (by positivity)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ p (fun _ => e)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he] at hc
  calc
    s * (c * s) = ∑ i, p i * (c * p i) := by
      rw [show s * (c * s) = c * s ^ 2 by ring, hs', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, p i * (h i + e) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hp i)
    _ ≤ _ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      exact add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hc

theorem aggregate (ξ : Source n) (H : Fin n × Fin n → ℝ) {c e : ℝ}
    (he : 0 ≤ e) (hl : ∀ j k, c * ‖ξ j‖ * ‖ξ k‖ ≤ H (j,k) + e) :
    c * ‖ξ‖ ^ 2 ≤ Real.sqrt (∑ i, H i ^ 2) + n * e := by
  let p (i : Fin n × Fin n) := ‖ξ i.1‖ * ‖ξ i.2‖
  have hs : Real.sqrt (∑ i, p i ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
    simp only [p, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← sq,
      Real.sqrt_sq (show 0 ≤ ∑ i, ‖ξ i‖ ^ 2 by positivity)]
  have h := contract (p := p) (h := H) (c := c) (fun i => by unfold p; positivity)
    he (fun i => by unfold p; rw [← mul_assoc]; exact hl _ _)
  rwa [hs, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
    Real.sqrt_sq (Nat.cast_nonneg _)] at h

end
end SedenionicHopf.WindowMatrix
