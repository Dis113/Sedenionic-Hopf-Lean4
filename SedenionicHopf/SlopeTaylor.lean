import SedenionicHopf.EuclideanWirtinger
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic remainder at the sign change in Theorem 20.11

Restrict the actual radial Schwartz test to a unit ray. Taylor expansion
of x ↦ r(√(1−x)) on [0,1/2] gives the linear coefficient −r'(1)/2.
The positive part is Lipschitz with constant one, so the same two-sided
remainder estimate applies to the positive part on this whole interval.
-/

namespace SedenionicHopf.SlopeTaylor

open Set EuclideanWirtinger

noncomputable section

variable {r : ℝ → ℝ}

/-- Any radial profile of the real part of a Schwartz test is C² away
from zero. Its values at negative arguments play no role. -/
theorem radial {n : ℕ} [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : ∀ x, (a x).re = r ‖x‖) : ContDiffOn ℝ 2 r (Ioi 0) := by
  let e : Source n := EuclideanSpace.single (0 : Fin n) (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have h : ContDiff ℝ 2 (fun t : ℝ => (a (t • e)).re) :=
    Complex.reCLM.contDiff.comp ((a.smooth 2).comp (contDiff_id.smul contDiff_const))
  apply h.contDiffOn.congr
  intro t ht
  rw [ha, norm_smul, he, mul_one, Real.norm_of_nonneg (le_of_lt ht)]

private theorem derivative (hr : ContDiffOn ℝ 2 r (Ioi 0)) :
    HasDerivAt (fun x : ℝ => r (Real.sqrt (1 - x))) (-deriv r 1 / 2) 0 := by
  have hi : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) (-1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).sqrt (by norm_num)
  have ha := hr.contDiffAt (Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have hd := (ha.differentiableAt (by decide)).hasDerivAt
  have hd' : HasDerivAt r (deriv r 1) (Real.sqrt (1 - 0)) := by simpa using hd
  convert hd'.comp 0 hi using 1
  ring

/-- Uniform two-sided Taylor estimate on the full normalized shell. -/
theorem remainder (hr : ContDiffOn ℝ 2 r (Ioi 0)) (h1 : r 1 = 0) (hd : deriv r 1 < 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      |max (r (Real.sqrt (1 - x))) 0 - (-deriv r 1 / 2) * x| ≤ K * x ^ 2 := by
  let f (x : ℝ) := r (Real.sqrt (1 - x))
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 < 1 - x := by linarith [hx.2]
  have hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) (1 / 2)) :=
    hr.comp ((contDiffOn_const.sub contDiffOn_id).sqrt (fun x hx => (hp x hx).ne'))
      (fun x hx => Real.sqrt_pos.2 (hp x hx))
  have hder : derivWithin f (Icc (0 : ℝ) (1 / 2)) 0 = -deriv r 1 / 2 :=
    (derivative hr).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc h _ (left_mem_Icc.mpr h.le))
  have hf0 : f 0 = 0 := by simp [f, h1]
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 1) h.le hf
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hlin : 0 ≤ (-deriv r 1 / 2) * x := mul_nonneg (by linarith) hx.1
  have ht : taylorWithinEval f 1 (Icc (0 : ℝ) (1 / 2)) 0 x = (-deriv r 1 / 2) * x := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ]
    simp [iteratedDerivWithin_one, hf0, mul_comm] at hder ⊢
    exact Or.inl hder
  have hb := hC x hx
  rw [ht, Real.norm_eq_abs, sub_zero] at hb
  have ha := abs_max_sub_max_le_abs (f x) ((-deriv r 1 / 2) * x) 0
  rw [max_eq_left hlin] at ha
  exact ha.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)))

/-- One-sided version used for bounding the shell multiplier. -/
theorem upper (hr : ContDiffOn ℝ 2 r (Ioi 0)) (h1 : r 1 = 0) (hd : deriv r 1 < 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      max (r (Real.sqrt (1 - x))) 0 ≤ (-deriv r 1 / 2) * x + K * x ^ 2 := by
  obtain ⟨K,hK,h⟩ := remainder hr h1 hd
  exact ⟨K,hK,fun x hx => by linarith only [(abs_le.mp (h x hx)).2]⟩

end
end SedenionicHopf.SlopeTaylor
