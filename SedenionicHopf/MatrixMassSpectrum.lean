import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trace bounds and their extremizers (Corollary 20.9a)

For a finite positive semidefinite complex matrix, the spectral theorem
identifies the first two trace moments with the first two power sums of
the eigenvalues. The lower gap is the sum of squared deviations from the
mean. The upper gap vanishes exactly when at most one eigenvalue is nonzero.
-/

namespace SedenionicHopf.MatrixMassSpectrum

open scoped ComplexOrder BigOperators

noncomputable section

variable {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ}

private theorem moments (hC : C.PosSemidef) :
    C.trace.re = ∑ i, hC.1.eigenvalues i ∧
    (C * C).trace.re = ∑ i, hC.1.eigenvalues i ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hC.1.eigenvectorUnitary
  have hu : U * star U = 1 := hC.1.eigenvectorUnitary.property.2
  have hdiag : star U * C * U = Matrix.diagonal (fun i => (hC.1.eigenvalues i : ℂ)) :=
    hC.1.star_mul_self_mul_eq_diagonal
  have htr (B : Matrix (Fin d) (Fin d) ℂ) : B.trace = (star U * B * U).trace := by
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  have hsq : star U * (C * C) * U = (star U * C * U) * (star U * C * U) := by
    calc
      _ = star U * C * (U * star U) * C * U := by
        rw [hu, Matrix.mul_one, ← Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  constructor
  · rw [htr C, hdiag, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  · rw [htr (C * C), hsq, hdiag, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, pow_two]

private theorem scalar_iff (hC : C.PosSemidef) (t : ℝ) :
    (∀ i, hC.1.eigenvalues i = t) ↔
      C = (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hC.1.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hC.1.eigenvalues i : ℂ))
  have hu : U * star U = 1 := hC.1.eigenvectorUnitary.property.2
  have hv : star U * U = 1 := hC.1.eigenvectorUnitary.property.1
  have hs : C = U * D * star U := hC.1.spectral_theorem
  have hdiag : star U * C * U = D := hC.1.star_mul_self_mul_eq_diagonal
  constructor
  · intro h
    have hd : D = (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      simp only [D, h, Matrix.smul_one_eq_diagonal]
    rw [hs, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
  · intro h i
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv] at hdiag
    have hi := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A i i).re) hdiag.symm
    simpa [D, Matrix.smul_one_eq_diagonal] using hi

private theorem variance (a : Fin d → ℝ) (hd : 0 < d) :
    ∑ i, (a i - (∑ j, a j) / (d : ℝ)) ^ 2 =
      (∑ i, a i ^ 2) - (∑ i, a i) ^ 2 / (d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The lower bound for the second trace moment in positive dimension. -/
theorem trace_lower (hC : C.PosSemidef) (hd : 0 < d) :
    C.trace.re ^ 2 / (d : ℝ) ≤ (C * C).trace.re := by
  rw [(moments hC).1, (moments hC).2, ← sub_nonneg, ← variance _ hd]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Equality at the lower endpoint means that the matrix is isotropic. -/
theorem trace_lower_eq_iff (hC : C.PosSemidef) (hd : 0 < d) :
    (C * C).trace.re = C.trace.re ^ 2 / (d : ℝ) ↔
      C = ((C.trace.re / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [(moments hC).1, (moments hC).2, ← scalar_iff hC, ← sub_eq_zero, ← variance _ hd,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

private theorem square_le (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin d) :
    a i ^ 2 ≤ (∑ j, a j) * a i := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (ha i)

/-- The upper bound includes the zero matrix and dimension zero. -/
theorem trace_upper (hC : C.PosSemidef) :
    (C * C).trace.re ≤ C.trace.re ^ 2 := by
  rw [(moments hC).1, (moments hC).2, pow_two (∑ i, hC.1.eigenvalues i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => square_le _ hC.eigenvalues_nonneg i

private theorem single_eigenvalue (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hm : 0 < ∑ i, a i) :
    (∑ i, a i ^ 2) = (∑ i, a i) ^ 2 ↔ Fintype.card {i // a i ≠ 0} = 1 := by
  rw [Fintype.card_eq_one_iff]
  constructor
  · intro he
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      have hz (i : Fin d) : a i = 0 := by
        by_contra hn
        exact h ⟨i, hn⟩
      simp [hz] at hm
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [pow_two (∑ i, a i), Finset.mul_sum] at he
    have hei := (Finset.sum_eq_sum_iff_of_le (fun j _ => square_le a ha j)).mp he i
      (Finset.mem_univ i)
    rw [pow_two] at hei
    have hsum : a i = ∑ j, a j := mul_right_cancel₀ hi hei
    have hz : ∑ j ∈ Finset.univ.erase i, a j = 0 := by
      apply add_right_cancel (b := a i)
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), zero_add, ← hsum]
    intro j
    apply Subtype.ext
    change j.val = i
    by_contra hji
    exact j.property ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha k)).mp hz j.val
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩))
  · rintro ⟨i, hi⟩
    have hz (j : Fin d) (_ : j ∈ Finset.univ) (hne : j ≠ i.val) : a j = 0 := by
      by_contra hj
      exact hne (congrArg Subtype.val (hi ⟨j, hj⟩))
    rw [Finset.sum_eq_single i.val (fun j hj hne => by rw [hz j hj hne, zero_pow (by decide)])
      (by simp), Finset.sum_eq_single i.val hz (by simp)]

/-- For positive trace the upper endpoint characterizes matrices of rank one. -/
theorem trace_upper_eq_iff (hC : C.PosSemidef) (hm : 0 < C.trace.re) :
    (C * C).trace.re = C.trace.re ^ 2 ↔ C.rank = 1 := by
  rw [(moments hC).1] at hm
  rw [(moments hC).1, (moments hC).2, hC.1.rank_eq_card_non_zero_eigs]
  exact single_eigenvalue _ hC.eigenvalues_nonneg hm

private theorem support_moments (a : Fin d → ℝ) :
    let r := Fintype.card {i // a i ≠ 0}
    (∑ i, a i) ^ 2 ≤ (r : ℝ) * ∑ i, a i ^ 2 ∧
      ((∑ i, a i) ^ 2 = (r : ℝ) * ∑ i, a i ^ 2 ↔
        ∀ i, a i ≠ 0 → a i = (∑ j, a j) / (r : ℝ)) := by
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  have h1 : ∑ i ∈ S, a i = ∑ i, a i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simpa [S] using hi
  have h2 : ∑ i ∈ S, a i ^ 2 = ∑ i, a i ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simpa [S, sq_eq_zero_iff] using hi
  have hr : Fintype.card {i // a i ≠ 0} = S.card := Fintype.card_subtype _
  dsimp only
  rw [hr, ← h1, ← h2]
  have hmem (i : Fin d) : i ∈ S ↔ a i ≠ 0 := by simp [S]
  simp_rw [← hmem]
  by_cases hs : S = ∅
  · simp [hs]
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr hs))
  have hv : ∑ i ∈ S, (a i - (∑ j ∈ S, a j) / (S.card : ℝ)) ^ 2 =
      (∑ i ∈ S, a i ^ 2) - (∑ i ∈ S, a i) ^ 2 / (S.card : ℝ) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  constructor
  · rw [mul_comm, ← div_le_iff₀ hp, ← sub_nonneg, ← hv]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [mul_comm, ← div_eq_iff hp.ne', eq_comm, ← sub_eq_zero, ← hv,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [sq_eq_zero_iff, sub_eq_zero]

private theorem scaled_projection_iff (hC : C.PosSemidef) (t : ℝ) :
    C * C = (t : ℂ) • C ↔ ∀ i, hC.1.eigenvalues i ≠ 0 → hC.1.eigenvalues i = t := by
  let U : Matrix (Fin d) (Fin d) ℂ := hC.1.eigenvectorUnitary
  have hu : U * star U = 1 := hC.1.eigenvectorUnitary.property.2
  have hdiag : star U * C * U = Matrix.diagonal (fun i => (hC.1.eigenvalues i : ℂ)) :=
    hC.1.star_mul_self_mul_eq_diagonal
  have hinj (B E : Matrix (Fin d) (Fin d) ℂ) :
      B = E ↔ star U * B * U = star U * E * U := by
    have hinv (A : Matrix (Fin d) (Fin d) ℂ) : U * (star U * A * U) * star U = A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc,
        hu, Matrix.mul_one]
    exact ⟨fun h => by rw [h], fun h => by rw [← hinv B, h, hinv]⟩
  have hsq : star U * (C * C) * U = (star U * C * U) * (star U * C * U) := by
    calc
      _ = star U * C * (U * star U) * C * U := by
        rw [hu, Matrix.mul_one, ← Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hinj, hsq, Matrix.mul_smul, Matrix.smul_mul, hdiag, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_smul, Matrix.diagonal_eq_diagonal_iff]
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  constructor
  · exact fun h i hi => mul_right_cancel₀ hi (h i)
  · intro h i
    by_cases hi : hC.1.eigenvalues i = 0
    · simp [hi]
    · rw [h i hi]

/-- The dimension factor can be replaced by the rank, even for singular matrices. -/
theorem trace_rank_lower (hC : C.PosSemidef) :
    C.trace.re ^ 2 ≤ (C.rank : ℝ) * (C * C).trace.re := by
  rw [(moments hC).1, (moments hC).2, hC.1.rank_eq_card_non_zero_eigs]
  exact (support_moments hC.1.eigenvalues).1

/-- Equality in the rank bound holds precisely for scalar multiples of orthogonal
projections. The identity also covers the zero matrix. -/
theorem trace_rank_lower_eq_iff (hC : C.PosSemidef) :
    C.trace.re ^ 2 = (C.rank : ℝ) * (C * C).trace.re ↔
      C * C = ((C.trace.re / (C.rank : ℝ) : ℝ) : ℂ) • C := by
  rw [scaled_projection_iff hC, (moments hC).1, (moments hC).2,
    hC.1.rank_eq_card_non_zero_eigs]
  exact (support_moments hC.1.eigenvalues).2

end

end SedenionicHopf.MatrixMassSpectrum
