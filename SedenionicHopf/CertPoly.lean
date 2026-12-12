import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Integer coefficient lists for the planar Fourier certificate

The constant coefficient comes first. Multiplication by a linear factor
carries a single integer through the list. No truncation or trimming of
leading zeros is needed for the degree bounds.
-/

namespace SedenionicHopf.CertPoly

open Polynomial

noncomputable def poly : List ℤ → ℝ[X]
  | [] => 0
  | x :: xs => C (x : ℝ) + X * poly xs

theorem coeff_poly (l : List ℤ) (i : ℕ) :
    (poly l).coeff i = ((l.getD i 0 : ℤ) : ℝ) := by
  induction l generalizing i with
  | nil => simp [poly]
  | cons x xs ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp only [poly,coeff_add,coeff_C,coeff_X_mul,ih,List.getD_cons_succ]; simp

theorem degree {l : List ℤ} (h : l ≠ []) : (poly l).natDegree < l.length := by
  rw [Nat.lt_iff_le_pred (List.length_pos_iff.mpr h),natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_poly,List.getD_eq_default _ _ (by omega),Int.cast_zero]

theorem eval_zero (l : List ℤ) : (poly l).eval 0 = ((l.getD 0 0 : ℤ) : ℝ) := by
  rw [← coeff_zero_eq_eval_zero,coeff_poly]

theorem poly_scale (a : ℤ) (l : List ℤ) :
    poly (l.map (a * ·)) = C (a : ℝ) * poly l := by
  induction l with
  | nil => simp [poly]
  | cons x xs ih =>
    simp only [List.map_cons,poly,ih,Int.cast_mul,map_mul]
    ring

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: add xs ys

theorem poly_add (l k : List ℤ) : poly (add l k) = poly l + poly k := by
  induction l generalizing k with
  | nil => simp [add,poly]
  | cons x xs ih =>
    cases k with
    | nil => simp [add,poly]
    | cons y ys =>
      simp only [add,poly,ih,Int.cast_add,map_add]
      ring

theorem length_add (l k : List ℤ) : (add l k).length = max l.length k.length := by
  induction l generalizing k with
  | nil => simp [add]
  | cons x xs ih =>
    cases k with
    | nil => simp [add]
    | cons y ys => simp only [add,List.length_cons,ih]; omega

private def carry (a b : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, x :: xs => (a * x + c) :: carry a b (b * x) xs

def lin (a b : ℤ) (l : List ℤ) := carry a b 0 l

private theorem poly_carry (a b c : ℤ) (l : List ℤ) :
    poly (carry a b c l) = C (c : ℝ) + (C (a : ℝ) + C (b : ℝ) * X) * poly l := by
  induction l generalizing c with
  | nil => simp [carry,poly]
  | cons x xs ih =>
    simp only [carry,poly,ih,Int.cast_add,Int.cast_mul,map_add,map_mul]
    ring

theorem poly_lin (a b : ℤ) (l : List ℤ) :
    poly (lin a b l) = (C (a : ℝ) + C (b : ℝ) * X) * poly l := by
  simp [lin,poly_carry]

private theorem length_carry (a b c : ℤ) (l : List ℤ) :
    (carry a b c l).length = l.length + 1 := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [carry,List.length_cons,ih]

theorem length_lin (a b : ℤ) (l : List ℤ) : (lin a b l).length = l.length + 1 :=
  length_carry a b 0 l

end SedenionicHopf.CertPoly
