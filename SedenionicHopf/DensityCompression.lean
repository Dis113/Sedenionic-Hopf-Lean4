import Mathlib

/-!
# Compression to a prescribed complex support

An isometric column matrix identifies all complex density matrices on its
column space with the smaller density matrices. Positivity, trace and the
inverse identities are proved for the actual matrix operations.
-/

namespace SedenionicHopf.DensityCompression

open Matrix
open scoped Matrix ComplexOrder

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Extension from coordinates on a support to the ambient matrix space. -/
def expand (U : Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ where
  toFun D := U * D * Uᴴ
  map_add' D E := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c D := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Compression of an ambient matrix to the coordinates of a support. -/
def compress (U : Matrix m n ℂ) : Matrix m m ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun R := Uᴴ * R * U
  map_add' R S := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c R := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [Fintype m] in
@[simp] theorem expand_apply (U : Matrix m n ℂ) (D : Matrix n n ℂ) :
    expand U D = U * D * Uᴴ := rfl

omit [Fintype n] in
@[simp] theorem compress_apply (U : Matrix m n ℂ) (R : Matrix m m ℂ) :
    compress U R = Uᴴ * R * U := rfl

theorem compress_expand [DecidableEq n] (U : Matrix m n ℂ)
    (hU : Uᴴ * U = 1) (D : Matrix n n ℂ) :
    compress U (expand U D) = D := by
  change Uᴴ * (U * D * Uᴴ) * U = D
  calc
    _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [hU]; simp

theorem expand_injective [DecidableEq n] (U : Matrix m n ℂ)
    (hU : Uᴴ * U = 1) : Function.Injective (expand U) := by
  intro D E h
  have hc := congrArg (compress U) h
  simpa only [compress_expand U hU] using hc

theorem trace_expand [DecidableEq n] (U : Matrix m n ℂ)
    (hU : Uᴴ * U = 1) (D : Matrix n n ℂ) :
    Matrix.trace (expand U D) = Matrix.trace D := by
  change Matrix.trace (U * D * Uᴴ) = Matrix.trace D
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem expand_psd (U : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hD : D.PosSemidef) : (expand U D).PosSemidef :=
  hD.mul_mul_conjTranspose_same U

theorem compress_psd (U : Matrix m n ℂ) (R : Matrix m m ℂ)
    (hR : R.PosSemidef) : (compress U R).PosSemidef :=
  hR.conjTranspose_mul_mul_same U

theorem expand_range_le (U : Matrix m n ℂ) (D : Matrix n n ℂ) :
    LinearMap.range (expand U D).mulVecLin ≤ LinearMap.range U.mulVecLin := by
  rintro y ⟨x, rfl⟩
  refine ⟨D *ᵥ (Uᴴ *ᵥ x), ?_⟩
  change U *ᵥ (D *ᵥ (Uᴴ *ᵥ x)) = (U * D * Uᴴ) *ᵥ x
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem projection_mul_eq [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (R : Matrix m m ℂ)
    (hR : LinearMap.range R.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    (U * Uᴴ) * R = R := by
  have hfixed : ∀ x : m → ℂ, (U * Uᴴ) *ᵥ (R *ᵥ x) = R *ᵥ x := by
    intro x
    obtain ⟨v, hv⟩ := hR (show R *ᵥ x ∈ LinearMap.range R.mulVecLin from ⟨x, rfl⟩)
    change U *ᵥ v = R *ᵥ x at hv
    calc
      _ = (U * Uᴴ) *ᵥ (U *ᵥ v) := by rw [hv]
      _ = U *ᵥ ((Uᴴ * U) *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ x := by rw [hU, Matrix.one_mulVec, hv]
  ext i j
  have h := congrFun (hfixed (Pi.single j 1)) i
  simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.transpose_apply] using h

theorem expand_compress [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (R : Matrix m m ℂ)
    (hH : R.IsHermitian)
    (hR : LinearMap.range R.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    expand U (compress U R) = R := by
  have hp := projection_mul_eq U hU R hR
  have hq : R * (U * Uᴴ) = R := by
    have h := congrArg Matrix.conjTranspose hp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq] using h
  change U * (Uᴴ * R * U) * Uᴴ = R
  calc
    _ = (U * Uᴴ) * R * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = R := by rw [hp, hq]

/-- All positive, trace-one complex matrices whose image lies in `K`. -/
def supportedDensitySet (K : Submodule ℂ (m → ℂ)) : Set (Matrix m m ℂ) :=
  {R | R.PosSemidef ∧ Matrix.trace R = 1 ∧ LinearMap.range R.mulVecLin ≤ K}

/-- Compression is an exact parametrization of the supported density set. -/
theorem density_image [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) :
    expand U '' {D : Matrix n n ℂ | D.PosSemidef ∧ Matrix.trace D = 1} =
      supportedDensitySet (LinearMap.range U.mulVecLin) := by
  ext R
  constructor
  · rintro ⟨D, ⟨hD, ht⟩, rfl⟩
    exact ⟨expand_psd U D hD, (trace_expand U hU D).trans ht, expand_range_le U D⟩
  · rintro ⟨hR, ht, hsupport⟩
    have hback := expand_compress U hU R hR.isHermitian hsupport
    refine ⟨compress U R, ⟨compress_psd U R hR, ?_⟩, hback⟩
    calc
      Matrix.trace (compress U R) = Matrix.trace (expand U (compress U R)) :=
        (trace_expand U hU _).symm
      _ = 1 := by rw [hback, ht]

/-- An injective real-linear coordinate change preserves actual affine dimension. -/
theorem affineSpan_finrank_image
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (f : V →ₗ[ℝ] W)
    (hf : Function.Injective f) (S : Set V) :
    Module.finrank ℝ (affineSpan ℝ (f '' S)).direction =
      Module.finrank ℝ (affineSpan ℝ S).direction := by
  change Module.finrank ℝ (affineSpan ℝ (f.toAffineMap '' S)).direction = _
  rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective f hf (affineSpan ℝ S).direction).finrank_eq.symm

end
end SedenionicHopf.DensityCompression
