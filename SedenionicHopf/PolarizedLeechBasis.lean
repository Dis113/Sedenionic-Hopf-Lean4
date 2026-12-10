import SedenionicHopf.PolarizedLeechData
import SedenionicHopf.PolarizedCoordinates

/-!
# Real basis and covolume of the dimension-twelve example in Proposition 20.6

In real coordinates the unscaled triangular matrix has diagonal entries
1, eleven twos, a negative four, ten fours and 8. The negative sign comes
from the reflection of coordinate 12. Division by √8 in each of the
24 real dimensions leaves determinant −1.
-/

namespace SedenionicHopf.PolarizedLeechBasis

open EuclideanWirtinger PolarizedLeechData PolarizedCoordinates MeasureTheory
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem coordinates (i j : Fin 24) :
    (reference 12).toBasis.toMatrix vec i j = (mat i j : ℝ) / √8 := by
  have hv (k : Fin 12) : vec j k = ((mat (k.castAdd 12) j : ℂ) +
      (mat (k.natAdd 12) j : ℂ) * Complex.I) / (↑(√8) : ℂ) := rfl
  induction i using Fin.addCases (m := 12) (n := 12)
  · rw [coordinates_re, hv]
    simp
  · rw [coordinates_im, hv]
    simp

private theorem lower (i j : Fin 24) (hij : i < j) : mat i j = 0 := by
  have hv : i.val < j.val := hij
  have hj : j ≠ 0 := by intro h; rw [h] at hv; exact Nat.not_lt_zero _ hv
  have hi : i ≠ 23 := by intro h; rw [h] at hv; change 23 < j.val at hv; omega
  have hraw : raw i j = 0 := by
    by_cases h : j.val < 12
    · have h' := hv.trans h
      simp [raw, hj, h, h', hij.ne]
    · simp [raw, hj, h, hi, hij.ne]
  simp [mat, hraw]

private theorem prod_diag : (∏ i : Fin 24, mat i i) = -(8 ^ 12 : ℤ) := by
  decide +kernel

private theorem det_vec : (reference 12).toBasis.det vec = -1 := by
  refine det_of_lower (n := 12) vec (fun i j => (mat i j : ℝ) / √8) coordinates ?_ ?_
  · intro i j hij
    simp only [lower i j hij, Int.cast_zero, zero_div]
  change (∏ i : Fin 24, (mat i i : ℝ) / √8) = -1
  rw [Finset.prod_div_distrib, ← Int.cast_prod, prod_diag, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, show 24 = 2 * 12 from rfl, pow_mul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

private theorem is_basis :
    LinearIndependent ℝ vec ∧ Submodule.span ℝ (Set.range vec) = ⊤ :=
  (is_basis_iff_det (reference 12).toBasis).mpr (by rw [det_vec]; exact isUnit_one.neg)

/-- All 24 columns form a basis over the reals. -/
def basis : Basis (Fin 24) ℝ (Source 12) := Basis.mk is_basis.1 is_basis.2.ge

theorem coe_basis : ⇑basis = vec := Basis.coe_mk _ _

theorem basis_apply (i : Fin 24) : basis i = vec i := congrFun coe_basis i

theorem volume_basis : volume.real (ZSpan.fundamentalDomain basis) = 1 := by
  rw [cell_volume (n := 12), coe_basis, det_vec, abs_neg, abs_one]

end

end SedenionicHopf.PolarizedLeechBasis
