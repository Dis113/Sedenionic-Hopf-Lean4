import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# A complex line through two points of the inner ball

The two conjugate parameters on the imaginary axis interpolate the desired
points. The whole rectangle and its reflection stay inside the domain of
the lift. The direction has norm at most one even for coinciding points.
-/

namespace SedenionicHopf.PolarizationLine

open Metric
open scoped ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Interpolation and separation on the rectangle used in Lemma 20.4. -/
theorem exists_line {Q H : ℝ} (hQ : 0 < Q) (_hH : 0 < H) (hsmall : H ≤ Q ^ 2 / 8)
    {z w : E} (hz : z ∈ ball (0 : E) (Q ^ 2 / 4)) (hw : w ∈ ball (0 : E) (Q ^ 2 / 4)) :
    ∃ γ : ℂ → E, Differentiable ℂ γ ∧
      γ (((‖z - w‖ / 2 : ℝ) : ℂ) * Complex.I) = z ∧
      γ (conj (((‖z - w‖ / 2 : ℝ) : ℂ) * Complex.I)) = w ∧
      ∀ t : ℂ, |t.re| ≤ Q ^ 2 / 2 → 0 ≤ t.im → t.im ≤ H →
        γ t ∈ ball 0 (Q ^ 2) ∧ γ (conj t) ∈ ball 0 (Q ^ 2) ∧
        ‖γ t - γ (conj t)‖ ≤ 2 * t.im := by
  let p : E := (1 / 2 : ℂ) • (z + w)
  let c : ℂ := (‖z - w‖ : ℂ) * Complex.I
  let u : E := c⁻¹ • (z - w)
  have hc : ‖c‖ = ‖z - w‖ := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg (norm_nonneg _), mul_one]
  have hu : ‖u‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, hc]
    by_cases he : z = w
    · simp [he]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))]
  have hcu : c • u = z - w := by
    by_cases he : z = w
    · simp [u, he]
    · have hc0 : c ≠ 0 := by
        apply norm_ne_zero_iff.mp
        rw [hc]
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
      exact smul_inv_smul₀ hc0 _
  have harg : ((‖z - w‖ / 2 : ℝ) : ℂ) * Complex.I = (1 / 2 : ℂ) * c := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, c]
    ring
  have hconj : conj c = -c := by simp [c]
  refine ⟨fun t => p + t • u, differentiable_const _ |>.add
    (differentiable_id.smul_const u), ?_, ?_, ?_⟩
  · dsimp only
    rw [harg, mul_smul, hcu]
    dsimp only [p]
    module
  · dsimp only
    rw [harg, map_mul, hconj, map_div₀, map_one, map_ofNat, mul_smul, neg_smul, hcu]
    dsimp only [p]
    module
  intro t ht hi hiH
  rw [mem_ball, dist_zero_right] at hz hw
  have hp : ‖p‖ < Q ^ 2 / 4 := by
    dsimp only [p]
    rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
    linarith [norm_add_le z w]
  have hnorm : ‖t‖ ≤ Q ^ 2 / 2 + H := by
    refine (Complex.norm_le_abs_re_add_abs_im t).trans ?_
    rw [abs_of_nonneg hi]
    exact add_le_add ht hiH
  have hmem (s : ℂ) (hs : ‖s‖ ≤ Q ^ 2 / 2 + H) : p + s • u ∈ ball (0 : E) (Q ^ 2) := by
    rw [mem_ball, dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul s u]
    have hx := mul_le_of_le_one_right (norm_nonneg s) hu
    linarith only [hp, hx, hs, hsmall, sq_pos_of_pos hQ]
  refine ⟨hmem t hnorm, hmem (conj t) (by rwa [Complex.norm_conj]), ?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans_eq ?_
  rw [Complex.sub_conj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by positivity)]

end

end SedenionicHopf.PolarizationLine
