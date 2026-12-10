import SedenionicHopf.WindowTail

/-!
# Inverse multiplier bounds on the expanded annulus

The lower radius supplies the factor Q^(-1/2) on both error terms.
For the last potential term a coarse upper bound Q² is sufficient.
-/

namespace SedenionicHopf.WindowBand

open MeasureTheory EuclideanWirtinger
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {μ t Q S R : ℝ}

def annulus (S R : ℝ) : Set (Source n) :=
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹) ^ 2
  {ξ | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}

theorem measurable (n : ℕ) (S R : ℝ) : MeasurableSet (annulus (n := n) S R) := by
  have hm : Measurable (fun ξ : Source n => ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹) ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private theorem gain {a r : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) (hr : 0 ≤ r)
    (h : a * Q ≤ r ^ 2) :
    let Z := 4 / (π * Real.sqrt a) + 1 / (π ^ 2 * a)
    4 * π * r ≤ Z / Real.sqrt Q * (π ^ 2 * r ^ 2) ∧
    1 ≤ Z / Real.sqrt Q * (π ^ 2 * r ^ 2) := by
  intro Z
  have hq := zero_lt_one.trans_le hQ
  have hs : Real.sqrt a * Real.sqrt Q ≤ r := by
    rw [← Real.sqrt_mul ha.le, Real.sqrt_le_iff]
    exact ⟨hr,h⟩
  have hq' : Real.sqrt Q ≤ Q := Real.sqrt_le_iff.mpr ⟨hq.le, le_self_pow₀ hQ (by decide)⟩
  constructor
  · calc
      _ = (4 / (π * Real.sqrt a)) / Real.sqrt Q *
          (π ^ 2 * (r * (Real.sqrt a * Real.sqrt Q))) := by field_simp; ring
      _ ≤ _ := by
        rw [sq r]
        have hz : 4 / (π * Real.sqrt a) ≤ Z := le_add_of_nonneg_right (by positivity)
        gcongr
  · calc
      (1 : ℝ) = (1 / (π ^ 2 * a)) / Real.sqrt Q *
          (π ^ 2 * (a * Real.sqrt Q)) := by field_simp; ring
      _ ≤ _ := by
        have hz : 1 / (π ^ 2 * a) ≤ Z := le_add_of_nonneg_left (by positivity)
        have hx := (mul_le_mul_of_nonneg_left hq' ha.le).trans h
        gcongr

theorem bounds (hQ : 1 ≤ Q) (hS : 1 ≤ S) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hR : R ^ 2 = μ * Q + t) (hq : 8 * (μ + t) ≤ Q) :
    let Z := 4 / (π * Real.sqrt (μ / 3)) + 1 / (π ^ 2 * (μ / 3))
    ∀ ξ : Source n, ξ ∈ annulus S R → ‖ξ‖ ^ 2 ≤ Q ^ 2 ∧
      4 * π * ‖ξ‖ ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2) ∧
      1 ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2) := by
  intro Z ξ hξ
  obtain ⟨hl,hu⟩ := WindowTail.annular_bounds (ξ := ξ) hQ hS hμ ht hR hq hξ.1 hξ.2
  exact ⟨hu,gain (by positivity : 0 < μ / 3) hQ (norm_nonneg ξ) (by linarith)⟩

end
end SedenionicHopf.WindowBand
