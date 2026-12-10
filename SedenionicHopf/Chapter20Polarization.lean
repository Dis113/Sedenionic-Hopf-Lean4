import SedenionicHopf.GrowingPolarization
import SedenionicHopf.PolarizationLine
import SedenionicHopf.PolarizationScale
import SedenionicHopf.RectangleMaximum

/-!
# Lemma 20.4 with explicit finite parameters

The strip is a finite rectangle. Its horizontal edges are controlled by
the diagonal error and Cauchy–Schwarz. A quadratic correction to the affine
barrier costs at most one in the exponent on the imaginary axis. This
permits an affine output prefactor even if the input error is large.
-/

namespace SedenionicHopf.Chapter20Polarization

open Metric ProjectiveProjector RectangleMaximum GrowingPolarization PolarizationScale
open scoped ComplexConjugate

noncomputable section

variable {n d : ℕ} {G : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d)}

/-- An explicit version of the estimate, valid for every positive A with
8A ≤ Q². The prefactor P can be arbitrary and nonnegative. -/
theorem polarization_bound {Q A P : ℝ} (hQ : 4 ≤ Q) (hA : 0 < A)
    (hAQ : 8 * A ≤ Q ^ 2) (hP : 0 ≤ P)
    (hG : DifferentiableOn ℂ G (ball 0 (Q ^ 2)))
    (h0 : ∀ z ∈ ball 0 (Q ^ 2), G z ≠ 0)
    (hlog : ∀ z ∈ ball 0 (Q ^ 2),
      |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ P * Real.exp (-A))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 (Q ^ 2 / 4))
    (hw : w ∈ ball 0 (Q ^ 2 / 4)) (hr : ‖z - w‖ ≤ Real.sqrt (2 * A / Real.pi)) :
    Real.sqrt (Matrix.trace (projector (G z) * projector (G w))).re ≤
      (1 + cost P * Real.exp (-A)) * Real.exp (-Real.pi * ‖z - w‖ ^ 2 / 2) +
        cost P * Real.exp (-penalty A ‖z - w‖) := by
  have hQ0 : 0 < Q := by linarith
  have hcost := hP.trans (cost_ge hP)
  by_cases hsmall : P * Real.exp (-A) ≤ 1
  · obtain ⟨hfit, hscale⟩ := fits_box hQ hA hAQ
    have hH := height_pos hA
    obtain ⟨γ, hγ, hzγ, hwγ, hbox⟩ :=
      PolarizationLine.exists_line hQ0 hH hfit hz hw
    let s := box (Q ^ 2 / 2) (height A)
    have hmem (t : ℂ) (ht : t ∈ s) := hbox t ht.1 ht.2.1 ht.2.2
    have hF : DifferentiableOn ℂ (error G γ) s :=
      differentiableOn_error hG hγ (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2.1)
    have hbase (t : ℂ) (ht : t ∈ s) (hi : t.im = 0) :
        ‖error G γ t‖ ≤ edge P * Real.exp (-A) := by
      refine (error_base h0 hlog hsmall (hmem t ht).1 hi).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      unfold edge
      nlinarith [Real.exp_pos 1]
    have hall (t : ℂ) (ht : t ∈ s) : ‖error G γ t‖ ≤ edge P * Real.exp A := by
      obtain ⟨hx, hy, hd⟩ := hmem t ht
      refine (error_le h0 hlog hsmall hx hy).trans ?_
      apply mul_le_mul (le_mul_of_one_le_right (by positivity) (show 1 ≤ 1 + P by linarith))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (edge_nonneg hP)
      have hdist := hd.trans (mul_le_mul_of_nonneg_left ht.2.2 (by norm_num))
      calc
        _ ≤ Real.pi * (2 * height A) ^ 2 / 2 := by gcongr
        _ = A := by linarith only [height_sq hA.le,
          show Real.pi * (2 * height A) ^ 2 / 2 = 2 * Real.pi * height A ^ 2 by ring]
    have hy : ‖z - w‖ / 2 ≤ height A := by unfold height; gcongr
    have hf := axis_bound (by positivity) hH hA.le (edge_nonneg hP) hscale hF
      hbase hall (by positivity) hy
    have hu : (((‖z - w‖ / 2 : ℝ) : ℂ) * Complex.I) ∈ s := by
      simp only [s, box, Set.mem_setOf_eq, Complex.mul_re, Complex.mul_im, Complex.I_im,
        Complex.I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
        zero_sub, neg_zero, abs_zero, mul_one, add_zero]
      exact ⟨by positivity, by positivity, hy⟩
    have hh := sqrt_trace_le h0 hlog (hmem _ hu).1 (hmem _ hu).2.1
    rw [hzγ, hwγ] at hh
    exact hh.trans (combine hP hA hsmall hf)
  · have hd := penalty_le hA.le (norm_nonneg _) hr
    have h1 := Real.sqrt_le_sqrt (overlap_le_one (G z) (G w))
    rw [Real.sqrt_one] at h1
    refine h1.trans ((le_of_not_ge hsmall).trans ?_)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (cost_ge hP)
      (Real.exp_le_exp.mpr (neg_le_neg hd)) (Real.exp_pos _).le hcost)

/-- **Lemma 20.4.** The constant and threshold precede both dimensions, the
scale A and the lift. In fact only the upper bound on A/Q is needed. -/
theorem lemma_20_4 {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q ≥ Q₀, ∀ A : ℝ, 0 < A → A / Q ≤ B →
      ∀ n d : ℕ, ∀ G : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d),
      DifferentiableOn ℂ G (ball 0 (Q ^ 2)) →
      (∀ z ∈ ball 0 (Q ^ 2), G z ≠ 0) →
      (∀ z ∈ ball 0 (Q ^ 2),
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤ C * Q ^ C * Real.exp (-A)) →
      ∀ z ∈ ball 0 (Q ^ 2 / 4), ∀ w ∈ ball 0 (Q ^ 2 / 4),
      ‖z - w‖ ≤ Real.sqrt (2 * A / Real.pi) →
      Real.sqrt (Matrix.trace (projector (G z) * projector (G w))).re ≤
        (1 + C' * Q ^ C' * Real.exp (-A)) * Real.exp (-Real.pi * ‖z - w‖ ^ 2 / 2) +
          C' * Q ^ C' * Real.exp (-(Real.sqrt A - Real.sqrt (Real.pi / 2) * ‖z - w‖) ^ 2) := by
  have hp : 0 < cost C := by unfold cost edge; positivity
  refine ⟨cost C, hp, 4 + 8 * B, by positivity, ?_⟩
  intro Q hQ A hA hb n d G hG h0 hlog z hz w hw hr
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hAQ : 8 * A ≤ Q ^ 2 := by
    nlinarith [(div_le_iff₀ hQ0).mp hb, mul_le_mul_of_nonneg_right hQ hQ0.le]
  have hc : cost (C * Q ^ C) ≤ cost C * Q ^ cost C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ1 (cost_ge hC)) hp.le)
    unfold cost edge
    rw [mul_assoc (Real.exp 2) _ (Q ^ C), mul_assoc (Real.exp 1 + 1), add_mul 1 C, one_mul]
    gcongr
    exact Real.one_le_rpow hQ1 hC
  refine (polarization_bound (by linarith : 4 ≤ Q) hA hAQ (by positivity : 0 ≤ C * Q ^ C)
    hG h0 hlog hz hw hr).trans ?_
  unfold penalty
  gcongr

end
end SedenionicHopf.Chapter20Polarization
