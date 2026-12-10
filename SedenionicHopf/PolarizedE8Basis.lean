import SedenionicHopf.PolarizedE8Data
import SedenionicHopf.PolarizedCoordinates

/-!
# Real basis and covolume of the E₈ example in Proposition 20.6

In orthonormal coordinates ordered by the four real and then the four
imaginary parts, the generators form a lower triangular matrix. The
diagonal entries are 1/2, six ones, and 2.
-/

namespace SedenionicHopf.PolarizedE8Basis

open EuclideanWirtinger PolarizedE8Data PolarizedCoordinates MeasureTheory
open scoped InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem coordinates (i j : Fin 8) :
    (reference 4).toBasis.toMatrix vec i j = (mat i j : ℝ) / 2 := by
  have hv (k : Fin 4) : vec j k = ((mat (k.castAdd 4) j : ℂ) +
      (mat (k.natAdd 4) j : ℂ) * Complex.I) / 2 := rfl
  induction i using Fin.addCases (m := 4) (n := 4)
  · rw [coordinates_re, hv]
    simp
  · rw [coordinates_im, hv]
    simp

private theorem det_vec : (reference 4).toBasis.det vec = 1 := by
  refine det_of_lower (n := 4) vec (fun i j => (mat i j : ℝ) / 2) coordinates ?_ ?_
  · intro i j hij
    have hv : i.val < j.val := hij
    have hj : j ≠ 0 := by intro h; rw [h] at hv; exact Nat.not_lt_zero _ hv
    have hi : i ≠ 7 := by intro h; rw [h] at hv; change 7 < j.val at hv; omega
    simp [mat, hi, hj, hij.ne]
  have hdiag (i : Fin 8) : (mat i i : ℝ) / 2 =
      (if i = 0 then 1 / 2 else 1) * (if i = 7 then 2 else 1) := by
    have h07 : (0 : Fin 8) ≠ 7 := by decide
    by_cases h : i = 0
    · rw [h]; norm_num [mat, h07, h07.symm]
    by_cases k : i = 7
    · rw [k]; norm_num [mat, h07, h07.symm]
    norm_num [mat, h, k]
  simp only [hdiag, Finset.prod_mul_distrib]
  norm_num

private theorem is_basis :
    LinearIndependent ℝ vec ∧ Submodule.span ℝ (Set.range vec) = ⊤ :=
  (is_basis_iff_det (reference 4).toBasis).mpr (by rw [det_vec]; exact isUnit_one)

/-- The eight real generators, now packaged as an actual real basis. -/
def basis : Basis (Fin 8) ℝ (Source 4) := Basis.mk is_basis.1 is_basis.2.ge

theorem coe_basis : ⇑basis = vec := Basis.coe_mk _ _

theorem volume_basis : volume.real (ZSpan.fundamentalDomain basis) = 1 := by
  rw [cell_volume (n := 4), coe_basis, det_vec, abs_one]

end

end SedenionicHopf.PolarizedE8Basis
