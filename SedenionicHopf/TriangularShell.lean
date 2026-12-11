import SedenionicHopf.PolarizedCoordinates
import SedenionicHopf.PolarizedSpan
import SedenionicHopf.HexagonalShell

/-!
# The six shortest vectors in the triangular lattice

The two generators have the same length and angle 2π/3. Their oriented
area is one. The discrete quadratic form is exactly the one used in
the hexagonal Fourier expansion in Proposition 20.7.
-/

namespace SedenionicHopf.TriangularShell

open EuclideanWirtinger PolarizedCoordinates PolarizedMultiplier MeasureTheory
  HexagonalShell
open scoped InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private def side := Real.sqrt (2 / Real.sqrt 3)

private theorem side_sq : side ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)

private def vec (j : Fin 2) : Source 1 :=
  EuclideanSpace.single 0 (if j = 0 then (side : ℂ)
    else -side / 2 + side * (Real.sqrt 3 : ℝ) / 2 * Complex.I)

private theorem det_vec : (reference 1).toBasis.det vec = 1 := by
  have hre (j : Fin 2) : (reference 1).toBasis.toMatrix vec 0 j = (vec j 0).re :=
    coordinates_re (n := 1) vec 0 j
  have him (j : Fin 2) : (reference 1).toBasis.toMatrix vec 1 j = (vec j 0).im :=
    coordinates_im (n := 1) vec 0 j
  rw [Basis.det_apply, Matrix.det_fin_two, hre, hre, him, him]
  norm_num [vec, EuclideanSpace.single_apply]
  rw [show side * (side * Real.sqrt 3 / 2) = side ^ 2 * Real.sqrt 3 / 2 by ring, side_sq]
  field_simp

private theorem is_basis : LinearIndependent ℝ vec ∧ Submodule.span ℝ (Set.range vec) = ⊤ :=
  (is_basis_iff_det (reference 1).toBasis).mpr (by rw [det_vec]; exact isUnit_one)

/-- A real basis for the covolume-one triangular lattice in the complex line. -/
def basis : Basis (Fin 2) ℝ (Source 1) := Basis.mk is_basis.1 is_basis.2.ge

private theorem coe_basis : ⇑basis = vec := Basis.coe_mk _ _

theorem volume_basis : volume.real (ZSpan.fundamentalDomain basis) = 1 := by
  rw [cell_volume (n := 1), coe_basis, det_vec, abs_one]

/-- The imaginary Gram matrix for the oriented triangular basis. -/
def B (i j : Fin 2) : ℤ := (i.val : ℤ) - j.val

theorem integral (i j : Fin 2) : (⟪basis j, basis i⟫_ℂ).im = B i j := by
  have h := det_vec
  have hre (j : Fin 2) : (reference 1).toBasis.toMatrix vec 0 j = (vec j 0).re :=
    coordinates_re (n := 1) vec 0 j
  have him (j : Fin 2) : (reference 1).toBasis.toMatrix vec 1 j = (vec j 0).im :=
    coordinates_im (n := 1) vec 0 j
  rw [Basis.det_apply, Matrix.det_fin_two, hre, hre, him, him] at h
  rw [coe_basis, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  fin_cases i <;> fin_cases j <;> norm_num [B] <;> linarith

theorem norm_sq (r : Fin 2 → ℤ) :
    ‖point basis r‖ ^ 2 = 2 / Real.sqrt 3 * normSq (finTwoArrowEquiv ℤ r) := by
  change _ = _ * (normSq (r 0, r 1) : ℝ)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (sq_nonneg _),
    Complex.sq_norm, Complex.normSq_apply, coe_basis, point, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← side_sq]
  norm_num [vec, EuclideanSpace.single_apply, normSq]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem minimum (r : Fin 2 → ℤ) (hr : r ≠ 0) : 2 / Real.sqrt 3 ≤ ‖point basis r‖ ^ 2 := by
  rw [norm_sq]
  have hn := normSq_nonneg (finTwoArrowEquiv ℤ r)
  have hz : normSq (finTwoArrowEquiv ℤ r) ≠ 0 :=
    fun h => hr ((finTwoArrowEquiv ℤ).injective (normSq_eq_zero.mp h))
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast (show 1 ≤ normSq (finTwoArrowEquiv ℤ r) by omega)

/-- The shortest shell in the actual integer basis coordinates. -/
def shell : Finset (Fin 2 → ℤ) := unitShell.map (finTwoArrowEquiv ℤ).symm.toEmbedding

theorem mem_shell (r : Fin 2 → ℤ) :
    r ∈ shell ↔ ‖point basis r‖ ^ 2 = 2 / Real.sqrt 3 := by
  rw [shell, Finset.mem_map_equiv, Equiv.symm_symm, ← normSq_eq_one, norm_sq]
  have hp : 0 < 2 / Real.sqrt 3 := by positivity
  rw [mul_eq_left₀ hp.ne']
  norm_cast

theorem card_shell : shell.card = 6 := by
  rw [shell, Finset.card_map]
  decide

end
end SedenionicHopf.TriangularShell
