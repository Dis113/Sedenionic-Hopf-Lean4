import Mathlib

/-!
# Affine dimension of finite complex density matrices

The real affine hull of the positive-semidefinite trace-one matrices is the
trace-one hyperplane in the Hermitian matrices. Its direction is the kernel
of the real trace, and consequently has dimension `card n ^ 2 - 1`.

The spanning argument is algebraic: a traceless Hermitian matrix is a scalar
multiple of the difference of the two normalized Gram matrices `(I+H)^2`
and `(I-H)^2`. In particular no assertion about relative interiors is assumed.
-/

namespace SedenionicHopf.DensityGeometry

open Matrix Module
open scoped Matrix BigOperators ComplexOrder
noncomputable section

abbrev HermitianMatrix (n : Type*) := selfAdjoint (Matrix n n ℂ)

variable {n : Type*}

/-- The actual density matrices, regarded as a subset of the real vector
space of Hermitian matrices. -/
def densitySet (n : Type*) [Fintype n] : Set (HermitianMatrix n) :=
  {H | H.val.PosSemidef ∧ Matrix.trace H.val = 1}

@[simp] theorem realPart_selfAdjoint (H : HermitianMatrix n) :
    realPart H.val = H :=
  Subtype.ext H.property.coe_realPart

@[simp] theorem imaginaryPart_selfAdjoint (H : HermitianMatrix n) :
    imaginaryPart H.val = 0 := H.property.imaginaryPart

variable [Fintype n]

/-- Hermitian matrices form a finite-dimensional real vector space. -/
instance hermitianFiniteDimensional (n : Type*) [Fintype n] :
    FiniteDimensional ℝ (HermitianMatrix n) :=
  Module.Finite.of_surjective (realPart : Matrix n n ℂ →ₗ[ℝ] HermitianMatrix n)
    realPart_surjective

/-- Real and imaginary self-adjoint parts split every complex matrix. -/
def hermitianDecomposition (n : Type*) [Fintype n] :
    Matrix n n ℂ ≃ₗ[ℝ] HermitianMatrix n × HermitianMatrix n where
  toFun M := (realPart M, imaginaryPart M)
  invFun H := H.1.val + Complex.I • H.2.val
  left_inv M := realPart_add_I_smul_imaginaryPart M
  right_inv H := by
    rcases H with ⟨H, K⟩
    apply Prod.ext <;> simp
  map_add' M N := by simp
  map_smul' r M := by simp

/-- Hermitian complex `n × n` matrices have real dimension `card n ^ 2`. -/
theorem hermitian_finrank (n : Type*) [Fintype n] :
    finrank ℝ (HermitianMatrix n) = Fintype.card n ^ 2 := by
  have h := (hermitianDecomposition n).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex] at h
  nlinarith

/-- Real trace, as a real-linear functional on Hermitian matrices. -/
def realTrace (n : Type*) [Fintype n] : HermitianMatrix n →ₗ[ℝ] ℝ where
  toFun H := (Matrix.trace H.val).re
  map_add' H K := by simp [Matrix.trace_add]
  map_smul' r H := by simp [Matrix.trace_smul]

@[simp] theorem realTrace_apply (H : HermitianMatrix n) :
    realTrace n H = (Matrix.trace H.val).re := rfl

/-- A Hermitian trace has vanishing imaginary part. -/
theorem trace_eq_realTrace (H : HermitianMatrix n) :
    Matrix.trace H.val = (realTrace n H : ℂ) := by
  have hH : H.val.IsHermitian := H.property
  simp only [realTrace_apply, Matrix.trace, Matrix.diag_apply, Complex.re_sum,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (hH.coe_re_apply_self i).symm

/-- Multiplication by a nonnegative real number preserves matrix positivity. -/
theorem posSemidef_real_smul (M : Matrix n n ℂ) (hM : M.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) : (r • M).PosSemidef := by
  constructor
  · change (r • M)ᴴ = r • M
    simp only [Matrix.conjTranspose_smul, star_trivial, hM.isHermitian.eq]
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hM.2 x)
    apply Complex.nonneg_iff.mpr
    constructor
    · simpa only [Complex.smul_re, smul_eq_mul] using mul_nonneg hr hre
    · simp only [Complex.smul_im, smul_eq_mul, ← him, mul_zero]

/-- The Hermitian identity matrix. -/
def identity (n : Type*) [Fintype n] [DecidableEq n] : HermitianMatrix n :=
  ⟨1, Matrix.isHermitian_one.isSelfAdjoint⟩

variable [DecidableEq n]

@[simp] theorem realTrace_identity : realTrace n (identity n) = Fintype.card n := by
  simp [realTrace, identity, Matrix.trace_one]

/-- The real trace functional is nonzero in every positive dimension. -/
theorem realTrace_ne_zero [Nonempty n] : realTrace n ≠ 0 := by
  intro h
  have hh := congrArg (fun f : HermitianMatrix n →ₗ[ℝ] ℝ => f (identity n)) h
  have hp : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  simp only [realTrace_identity, LinearMap.zero_apply] at hh
  linarith

/-- The direction space of trace-one Hermitian matrices has codimension one. -/
theorem trace_kernel_finrank [Nonempty n] :
    finrank ℝ (LinearMap.ker (realTrace n)) = Fintype.card n ^ 2 - 1 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero (realTrace_ne_zero (n := n))
  rw [hermitian_finrank] at h
  omega

/-- A Gram matrix, bundled as Hermitian. -/
def gramMatrix (M : Matrix n n ℂ) : HermitianMatrix n :=
  ⟨Mᴴ * M, (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.isSelfAdjoint⟩

omit [DecidableEq n] in
@[simp] theorem gramMatrix_val (M : Matrix n n ℂ) :
    (gramMatrix M).val = Mᴴ * M := rfl

omit [DecidableEq n] in
/-- The trace of a Gram matrix is nonnegative. -/
theorem realTrace_gram_nonneg (M : Matrix n n ℂ) :
    0 ≤ realTrace n (gramMatrix M) := by
  have ht : realTrace n (gramMatrix M) = ∑ i, ∑ j, Complex.normSq (M j i) := by
    simp only [realTrace_apply, gramMatrix_val, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simpa using (congrArg Complex.re
      (Complex.normSq_eq_conj_mul_self (z := M j i))).symm
  rw [ht]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- Every trace-zero Hermitian direction is a scalar multiple of a difference
of two genuine positive-semidefinite trace-one matrices. -/
theorem traceless_as_density_difference [Nonempty n] (H : HermitianMatrix n)
    (hH0 : realTrace n H = 0) :
    ∃ (P N : HermitianMatrix n) (r : ℝ),
      P ∈ densitySet n ∧ N ∈ densitySet n ∧ H = r • (P - N) := by
  let c : ℝ := Fintype.card n + realTrace n (gramMatrix H.val)
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := add_pos_of_pos_of_nonneg hcard (realTrace_gram_nonneg H.val)
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hH : H.valᴴ = H.val := H.property
  have htH : Matrix.trace H.val = 0 := by
    rw [trace_eq_realTrace, hH0, Complex.ofReal_zero]
  have hplus : realTrace n (gramMatrix (1 + H.val)) = c := by
    simp only [realTrace_apply, gramMatrix_val, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hH, add_mul, mul_add, one_mul, mul_one,
      Matrix.trace_add, Matrix.trace_one, htH, add_zero, zero_add, Complex.add_re]
    simp [c, realTrace_apply, gramMatrix_val, hH]
  have hminus : realTrace n (gramMatrix (1 - H.val)) = c := by
    simp only [realTrace_apply, gramMatrix_val, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hH, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.trace_sub, Matrix.trace_one, htH, sub_zero, zero_sub, Complex.sub_re]
    simp [c, realTrace_apply, gramMatrix_val, hH]
  let P : HermitianMatrix n := c⁻¹ • gramMatrix (1 + H.val)
  let N : HermitianMatrix n := c⁻¹ • gramMatrix (1 - H.val)
  have hp : P ∈ densitySet n := by
    constructor
    · exact posSemidef_real_smul _ (Matrix.posSemidef_conjTranspose_mul_self _) _
        (inv_nonneg.mpr (le_of_lt hc))
    · rw [trace_eq_realTrace]
      have htP : realTrace n P = 1 := by
        change realTrace n (c⁻¹ • gramMatrix (1 + H.val)) = 1
        rw [map_smul, hplus, smul_eq_mul, inv_mul_cancel₀ hc0]
      rw [htP, Complex.ofReal_one]
  have hn : N ∈ densitySet n := by
    constructor
    · exact posSemidef_real_smul _ (Matrix.posSemidef_conjTranspose_mul_self _) _
        (inv_nonneg.mpr (le_of_lt hc))
    · rw [trace_eq_realTrace]
      have htN : realTrace n N = 1 := by
        change realTrace n (c⁻¹ • gramMatrix (1 - H.val)) = 1
        rw [map_smul, hminus, smul_eq_mul, inv_mul_cancel₀ hc0]
      rw [htN, Complex.ofReal_one]
  refine ⟨P, N, c / 4, hp, hn, ?_⟩
  have hdiff : gramMatrix (1 + H.val) - gramMatrix (1 - H.val) = (4 : ℝ) • H := by
    apply Subtype.ext
    change (1 + H.val)ᴴ * (1 + H.val) - (1 - H.val)ᴴ * (1 - H.val) = (4 : ℝ) • H.val
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hH, add_mul, sub_mul, mul_add, mul_sub,
      one_mul, mul_one]
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
    abel
  change H = (c / 4) • (c⁻¹ • gramMatrix (1 + H.val) -
    c⁻¹ • gramMatrix (1 - H.val))
  rw [← smul_sub, hdiff, smul_smul, smul_smul]
  have hr : c / 4 * c⁻¹ * 4 = 1 := by field_simp [hc0]; ring
  rw [hr, one_smul]

/-- At least one density matrix exists in every positive dimension. -/
theorem densitySet_nonempty [Nonempty n] : (densitySet n).Nonempty := by
  obtain ⟨P, N, r, hP, hN, he⟩ :=
    traceless_as_density_difference (0 : HermitianMatrix n) (map_zero _)
  exact ⟨P, hP⟩

/-- The direction of the affine hull is exactly the traceless Hermitian
subspace; positivity introduces no further affine equations. -/
theorem density_direction [Nonempty n] :
    (affineSpan ℝ (densitySet n)).direction = LinearMap.ker (realTrace n) := by
  rw [direction_affineSpan]
  apply le_antisymm
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro v ⟨P, hP, N, hN, rfl⟩
    change realTrace n (P - N) = 0
    have hp : realTrace n P = 1 := by
      simpa only [realTrace_apply, Complex.one_re] using congrArg Complex.re hP.2
    have hn : realTrace n N = 1 := by
      simpa only [realTrace_apply, Complex.one_re] using congrArg Complex.re hN.2
    rw [map_sub, hp, hn, sub_self]
  · intro H hH
    obtain ⟨P, N, r, hP, hN, he⟩ :=
      traceless_as_density_difference H (LinearMap.mem_ker.mp hH)
    rw [he]
    exact (vectorSpan ℝ (densitySet n)).smul_mem r (vsub_mem_vectorSpan ℝ hP hN)

/-- The real affine dimension of the complex density matrices is `k² - 1`. -/
theorem density_finrank [Nonempty n] :
    finrank ℝ (affineSpan ℝ (densitySet n)).direction = Fintype.card n ^ 2 - 1 := by
  rw [density_direction]
  exact trace_kernel_finrank

/-- The same density set in the full matrix space. -/
def matrixDensitySet (n : Type*) [Fintype n] : Set (Matrix n n ℂ) :=
  {R | R.PosSemidef ∧ Matrix.trace R = 1}

omit [DecidableEq n] in
/-- Forgetting the Hermitian bundle gives exactly the usual matrix definition. -/
theorem matrixDensitySet_eq_image : matrixDensitySet n =
    (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype '' densitySet n := by
  ext M
  constructor
  · intro hM
    exact ⟨⟨M, hM.1.isHermitian.isSelfAdjoint⟩, hM, rfl⟩
  · rintro ⟨H, hH, rfl⟩
    exact hH

/-- Affine dimension in the actual ambient matrix space, without bundling the
Hermitian condition in the point type. -/
theorem matrix_density_finrank [Nonempty n] :
    finrank ℝ (affineSpan ℝ (matrixDensitySet n)).direction = Fintype.card n ^ 2 - 1 := by
  have hm : Submodule.map (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype
      (vectorSpan ℝ (densitySet n)) =
      vectorSpan ℝ ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype '' densitySet n) :=
    (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.toAffineMap.vectorSpan_image_eq_submodule_map
  rw [matrixDensitySet_eq_image, direction_affineSpan, ← hm,
    Submodule.finrank_map_subtype_eq]
  rw [← direction_affineSpan]
  exact density_finrank

end
end SedenionicHopf.DensityGeometry
