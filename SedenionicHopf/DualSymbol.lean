import SedenionicHopf.DualCutoff
import SedenionicHopf.DualEnvelope

/-!
# Uniform derivative estimates for the thin-shell multiplier times the Gaussian

All normalized derivatives through order m have a common integrable
square majorant. The constants do not depend on h, R or λ.
-/

namespace SedenionicHopf.DualSymbol

open MeasureTheory Metric Filter EuclideanWirtinger DualGaussian DualEnvelope
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n m k : ℕ} {R lam : ℝ}

/-- The thin-shell multiplier at radius R. -/
def cutoff (R lam : ℝ) (ξ : Source n) : ℝ :=
  DualCutoff.chi (R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2)

/-- The real symbol whose inverse Fourier transform is L_h. -/
def symbol (R lam : ℝ) (h ξ : Source n) : ℝ := cutoff R lam ξ * G lam h ξ

theorem smooth (n : ℕ) (R lam : ℝ) : ContDiff ℝ ∞ (cutoff (n := n) R lam) :=
  DualCutoff.smooth.comp (contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const _))

theorem compact (n : ℕ) (hr : 1 ≤ R) (hl : 1 ≤ lam) (hu : lam ≤ 2) :
    HasCompactSupport (cutoff (n := n) R lam) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Source n) (3 * R))
  intro ξ hx
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact DualCutoff.supported hr hl hu hx.le

theorem regular (hr : 1 ≤ R) (hl : 1 ≤ lam) (hu : lam ≤ 2) (h : Source n) :
    ContDiff ℝ ∞ (symbol R lam h) ∧ HasCompactSupport (symbol R lam h) :=
  ⟨(smooth n R lam).mul (DualGaussian.smooth lam h), (compact n hr hl hu).mul_right⟩

private theorem on_support (hr : 1 ≤ R) (hl : 1 ≤ lam) (hu : lam ≤ 2) (h ξ : Source n)
    (hne : iteratedFDeriv ℝ k (symbol R lam h) ξ ≠ 0) : ‖ξ‖ ≤ 3 * R := by
  have hs : tsupport (symbol R lam h) ⊆ closedBall 0 (3 * R) := by
    refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
    intro x hx
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    unfold symbol cutoff
    rw [DualCutoff.supported hr hl hu hx.le, zero_mul]
  have ht := hs (support_iteratedFDeriv_subset (𝕜 := ℝ) k hne)
  simpa only [mem_closedBall, dist_zero_right] using ht

private theorem order (n k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ h ξ : Source n,
        (1 + ‖h‖ / R) ^ m * ‖iteratedFDeriv ℝ k (symbol R lam h) ξ‖ ≤
          C * R ^ k * Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2| / 2) *
            Real.exp (-π * ‖h + center lam ξ‖ ^ 2 / 8) := by
  choose A hA ha using DualCutoff.shell n
  choose B hB hb using fun j => DualGaussian.shifted n j m
  let c (i : ℕ) := (k.choose i : ℝ) * A i * B (k-i)
  have hc (i : ℕ) : 0 ≤ c i := mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _)
  refine ⟨∑ i ∈ Finset.range (k+1), c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro R lam hr hl hu h ξ
  have hr' : 0 < R := by linarith
  by_cases hne : iteratedFDeriv ℝ k (symbol R lam h) ξ = 0
  · rw [hne, norm_zero, mul_zero]
    have hsum := Finset.sum_nonneg (s := Finset.range (k+1)) (fun i _ => hc i)
    positivity
  have hx := on_support hr hl hu h ξ hne
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le (smooth n R lam) (DualGaussian.smooth lam h) ξ hk)
    (by positivity : 0 ≤ (1 + ‖h‖ / R) ^ m)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hir := pow_le_pow_right₀ hr (show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have he : ‖iteratedFDeriv ℝ i (cutoff R lam) ξ‖ ≤
      R ^ k * A i * Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2| / 2) :=
    (ha i hr hl hu ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hir (hA i)) (Real.exp_nonneg _))
  rw [← mul_assoc, mul_comm ((1 + ‖h‖ / R) ^ m), mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (hb (k-i) hr hl hu h ξ hx) (by positivity)
    (mul_nonneg (by positivity) (he.trans' (norm_nonneg _)))).trans_eq ?_
  unfold c
  ring

private theorem half_sq (a : ℝ) : Real.exp (a / 2) ^ 2 = Real.exp a := by
  rw [sq, ← Real.exp_add, add_halves]

/-- Normalized derivatives with the full h weight and both tails. -/
theorem derivatives (n m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ h : Source n, ∀ k ≤ m, ∀ ξ : Source n,
        ((1 + ‖h‖ / R) ^ m * ‖iteratedFDeriv ℝ k (symbol R lam h) ξ‖) ^ 2 ≤
          R ^ (2*k) * (D * envelope R lam h ξ) := by
  choose C hC hc using fun i => order n i m
  let A := ∑ i ∈ Finset.range (m+1), C i
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  intro R lam hr hl hu h k hk ξ
  have hr' : 0 < R := by linarith
  have he : C k ≤ A := Finset.single_le_sum (f := C) (fun i _ => hC i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hh := (hc k hr hl hu h ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
      (Real.exp_nonneg _)) (Real.exp_nonneg _))
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  unfold envelope shell
  rw [mul_pow, mul_pow, mul_pow, half_sq,
    show -π * ‖h + center lam ξ‖ ^ 2 / 8 = (-π * ‖h + center lam ξ‖ ^ 2 / 4) / 2 by ring,
    half_sq, ← pow_mul, Nat.mul_comm 2 k]
  ring

end
end SedenionicHopf.DualSymbol
