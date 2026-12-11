import SedenionicHopf.PatchVectors

/-!
# A single separation scale for polarization, truncation and window decay
-/

namespace SedenionicHopf.PatchScale

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay PatchVectors
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

/-- The first restriction comes from Lemma 20.4, the second from
the truncation error and the third from the Gaussian window. -/
def scale (B κ : ℝ) : ℝ :=
  min (Real.sqrt (B / (4 * π))) (min (1 / 4) (1 / (4 * κ)))

variable {B : ℝ}

theorem scale_pos (hB : 0 < B) (hκ : 0 < κ) : 0 < scale B κ := by
  unfold scale
  positivity

theorem truncation {r : ℝ} (hQ : 1 ≤ Q) (hr : 0 ≤ r)
    (h : r ≤ scale B κ * Real.sqrt Q) :
    Real.exp (-π * (Q ^ 2) ^ 2 / 16) ≤ Real.exp (-π * r ^ 2 / 2) := by
  have hq : 0 < Q := by linarith
  have h₁ : scale B κ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ := pow_le_pow_left₀ hr (h.trans
    (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg Q))) 2
  rw [mul_pow, Real.sq_sqrt hq.le] at h₂
  have h₃ : Q ≤ (Q ^ 2) ^ 2 :=
    (le_self_pow₀ hQ (by decide : 2 ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ hQ) (by decide : 2 ≠ 0))
  rw [Real.exp_le_exp]
  have he : r ^ 2 / 2 ≤ (Q ^ 2) ^ 2 / 16 := by linarith
  linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]

theorem exterior {r : ℝ} (hκ : 0 < κ) (hQ : 0 < Q) (hr : 0 ≤ r)
    (h : r ≤ scale B κ * Real.sqrt Q) {x : Source n}
    (hx : x ∉ ball (0 : Source n) (Q ^ 2 / 4)) :
    damp (width κ Q) x ≤ Real.exp (-π * r ^ 2 / 2) := by
  rw [mem_ball, dist_zero_right, not_lt] at hx
  have h₁ : scale B κ ≤ 1 / (4 * κ) := (min_le_right _ _).trans (min_le_right _ _)
  have h₂ := pow_le_pow_left₀ hr (h.trans
    (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg Q))) 2
  rw [mul_pow, Real.sq_sqrt hQ.le] at h₂
  have hw : 0 < width κ Q ^ 2 := by rw [width_sq κ hQ.le]; positivity
  have he : r ^ 2 * width κ Q ^ 2 ≤ ‖x‖ ^ 2 := by
    calc
      _ ≤ ((1 / (4 * κ)) ^ 2 * Q) * width κ Q ^ 2 :=
        mul_le_mul_of_nonneg_right h₂ hw.le
      _ = (Q ^ 2 / 4) ^ 2 := by rw [width_sq κ hQ.le]; field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx 2
  rw [damp, Real.exp_le_exp, div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hw)]
  linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]

end
end SedenionicHopf.PatchScale
