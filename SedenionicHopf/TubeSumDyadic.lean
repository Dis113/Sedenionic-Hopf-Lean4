import SedenionicHopf.TubeOverlap
import SedenionicHopf.TubeSumScales

/-!
# A single majorant for all shifted overlaps in a sector
-/

namespace SedenionicHopf.TubeSumDyadic

open MeasureTheory Metric Filter EuclideanWirtinger Tube TubeMass TubeOverlap
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Coefficient of the R^(2n-2) bound for a common row envelope. -/
def C (n : ℕ) : ℝ := (cost n * mass n) * (2 * 2^(2*n-2))

theorem C_nonneg (n : ℕ) : 0 ≤ C n :=
  mul_nonneg (mul_nonneg (cost_nonneg n) (mass_nonneg n)) (by positivity)

/-- A continuous, nonnegative envelope independent of the second direction
and the shift parameters. One widened tube per dyadic scale suffices. -/
theorem bound {n : ℕ} (hd : 2 ≤ n) {R : ℝ} {θ : Source n} (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) :
    ∃ E : Source n → ℝ, Continuous E ∧ Integrable E ∧ (∀ y, 0 ≤ E y) ∧
      (∫ y, E y) ≤ C n * R^(2*n-2) ∧
      ∀ {r l : ℝ} {φ : Source n}, 0 ≤ r → r ≤ 2*R → 1 ≤ l → ‖φ‖ = 1 → ‖θ-φ‖ ≤ 1 →
      ∀ y, (∫ x, tube R θ x * tube R φ (y + shift r l θ - shift r l φ - x)) ≤ E y := by
  obtain ⟨S,hS,hcover⟩ := TubeSumScales.bound (p := 2*n-2) (by omega) hR
  let F (k : ℕ) (y : Source n) := cost n * major R (2^k) θ y
  have hh (k : ℕ) : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hF (k : ℕ) (y : Source n) : 0 ≤ F k y :=
    mul_nonneg (cost_nonneg n) (major_nonneg hR (hh k) θ y)
  have hi (k : ℕ) : Integrable (F k) :=
    (major_bound hR (hh k) hθ).1.const_mul _
  refine ⟨fun y => ∑ k ∈ S, F k y, continuous_finset_sum _ fun k _ =>
    continuous_const.mul (continuous_major hR (hh k) θ),
    integrable_finset_sum _ (fun k _ => hi k), fun y =>
    Finset.sum_nonneg fun k _ => hF k y, ?_, ?_⟩
  · rw [integral_finset_sum S fun k _ => hi k]
    calc
      _ ≤ ∑ k ∈ S, (cost n * mass n) * ((2:ℝ)^k)^(2*n-2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold F
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (major_bound hR (hh k) hθ).2 (cost_nonneg n)
      _ ≤ _ := by
        rw [← Finset.mul_sum, C, mul_assoc (cost n * mass n)]
        exact mul_le_mul_of_nonneg_left hS (mul_nonneg (cost_nonneg n) (mass_nonneg n))
  · intro r l φ hr hr' hl hφ hclose y
    have hRp := zero_lt_one.trans_le hR
    have ht : 1 + R*‖θ-φ‖ ≤ 2*R := by
      linarith [mul_le_of_le_one_right hRp.le hclose]
    obtain ⟨k,hk,ha,hb⟩ := hcover (1+R*‖θ-φ‖) (le_add_of_nonneg_right (by positivity)) ht
    refine (intersect34 hR (hh k) hr hr' hl hθ hφ hclose ha hb y).trans ?_
    exact Finset.single_le_sum (f := fun j => F j y) (fun j _ => hF j y) hk

end
end SedenionicHopf.TubeSumDyadic
