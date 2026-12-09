import SedenionicHopf.FourierProjector
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.RowCol

/-!
# Line projectors from homogeneous coordinates

The matrix attached to a nonzero vector `u` is the actual normalized outer
product `u u* / sum |uᵢ|²`. Its trace, positivity and overlaps are proved
from this formula. The squared length below is Euclidean; it does not use
the default supremum norm on the coordinate function type.

The formula extends by zero at the zero vector. Assertions identifying a
projective line, in particular trace one, explicitly require a nonzero
vector. No holomorphic lift or Fubini--Study metric is assumed here.
-/

namespace SedenionicHopf.ProjectiveProjector

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder

noncomputable section

abbrev CVec (d : ℕ) := Fin d → ℂ
abbrev CMat (d : ℕ) := FourierProjector.CMat d

/-- Euclidean squared length of a vector of homogeneous coordinates. -/
def normSq {d : ℕ} (u : CVec d) : ℝ := ∑ i, Complex.normSq (u i)

/-- Hermitian product, conjugate-linear in the first argument. -/
def hermitianProduct {d : ℕ} (u v : CVec d) : ℂ := ∑ i, conj (u i) * v i

/-- The unnormalized outer product. -/
def outer {d : ℕ} (u : CVec d) : CMat d := fun i j => u i * conj (u j)

/-- The actual line projector, extended by zero at the zero vector. -/
def projector {d : ℕ} (u : CVec d) : CMat d :=
  fun i j => u i * conj (u j) / (normSq u : ℂ)

variable {d : ℕ}

theorem normSq_nonneg (u : CVec d) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

theorem normSq_eq_zero_iff (u : CVec d) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (u j))).mp h i (Finset.mem_univ i)
  · rintro rfl
    simp [normSq]

theorem normSq_pos (u : CVec d) (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (mt (normSq_eq_zero_iff u).mp hu))

theorem normSq_apply_le (u : CVec d) (i : Fin d) : Complex.normSq (u i) ≤ normSq u :=
  Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (u j)) (Finset.mem_univ i)

theorem normSq_eq_euclidean_norm_sq (u : CVec d) :
    normSq u = ‖(WithLp.equiv 2 (CVec d)).symm u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [normSq, Complex.normSq_eq_norm_sq]

theorem normSq_hermitianProduct_le (u v : CVec d) :
    Complex.normSq (hermitianProduct u v) ≤ normSq u * normSq v := by
  let u' : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (CVec d)).symm u
  let v' : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (CVec d)).symm v
  have hInner : @inner ℂ (EuclideanSpace ℂ (Fin d)) _ u' v' = hermitianProduct u v := by
    simp [u', v', EuclideanSpace.inner_piLp_equiv_symm, hermitianProduct,
      dotProduct, mul_comm]
  rw [normSq_eq_euclidean_norm_sq u, normSq_eq_euclidean_norm_sq v,
    Complex.normSq_eq_norm_sq, ← hInner]
  have h := norm_inner_le_norm (𝕜 := ℂ) u' v'
  nlinarith [norm_nonneg u', norm_nonneg v',
    norm_nonneg (@inner ℂ (EuclideanSpace ℂ (Fin d)) _ u' v')]

theorem projector_eq_smul_outer (u : CVec d) :
    projector u = (normSq u)⁻¹ • outer u := by
  ext i j
  simp [projector, outer, Matrix.smul_apply, Complex.real_smul, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

theorem isHermitian_projector (u : CVec d) : (projector u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [projector, mul_comm]

theorem trace_projector (u : CVec d) (hu : u ≠ 0) :
    Matrix.trace (projector u) = 1 := by
  have hn : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pos u hu))
  simp only [Matrix.trace, Matrix.diag_apply, projector]
  rw [← Finset.sum_div]
  simp only [Complex.mul_conj, ← Complex.ofReal_sum]
  exact div_self hn

/-- The normalized outer product is an idempotent orthogonal projector. -/
theorem projector_mul_self (u : CVec d) (hu : u ≠ 0) :
    projector u * projector u = projector u := by
  have hn : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pos u hu))
  have hSum : (∑ k, conj (u k) * u k) = (normSq u : ℂ) := by
    simp [normSq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  ext i j
  simp only [Matrix.mul_apply, projector]
  calc
    (∑ k, (u i * conj (u k) / (normSq u : ℂ)) *
        (u k * conj (u j) / (normSq u : ℂ))) =
        (u i * conj (u j) / ((normSq u : ℂ) * (normSq u : ℂ))) *
          (∑ k, conj (u k) * u k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = u i * conj (u j) / (normSq u : ℂ) := by
      rw [hSum]
      field_simp
      ring

theorem normSq_smul (c : ℂ) (u : CVec d) :
    normSq (c • u) = Complex.normSq c * normSq u := by
  simp [normSq, Complex.normSq_mul, Finset.mul_sum]

/-- A nonzero change of homogeneous scale leaves the line projector unchanged. -/
theorem projector_smul (c : ℂ) (hc : c ≠ 0) (u : CVec d) :
    projector (c • u) = projector u := by
  by_cases hu : u = 0
  · simp [hu, projector]
  have hn : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq_pos u hu))
  have hc' : conj c ≠ 0 := by simpa using hc
  ext i j
  simp only [projector, normSq_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem posSemidef_outer (u : CVec d) : (outer u).PosSemidef := by
  let C : Matrix (Fin d) (Fin 1) ℂ := fun i _ => u i
  have hC : outer u = C * Cᴴ := by
    ext i j
    simp [outer, C, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hC]
  exact Matrix.posSemidef_self_mul_conjTranspose C

theorem posSemidef_projector (u : CVec d) : (projector u).PosSemidef := by
  refine ⟨isHermitian_projector u, fun x => ?_⟩
  rw [projector_eq_smul_outer, Matrix.smul_mulVec_assoc, dotProduct_smul]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp ((posSemidef_outer u).2 x)
  apply Complex.nonneg_iff.mpr
  constructor
  · simpa only [Complex.smul_re, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr (normSq_nonneg u)) hre
  · simp only [Complex.smul_im, smul_eq_mul, ← him, mul_zero]

theorem trace_outer_mul_outer (u v : CVec d) :
    Matrix.trace (outer u * outer v) = (Complex.normSq (hermitianProduct u v) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outer,
    hermitianProduct, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The projector overlap is the normalized squared Hermitian product. -/
theorem re_trace_projector_mul (u v : CVec d) :
    (Matrix.trace (projector u * projector v)).re =
      Complex.normSq (hermitianProduct u v) / (normSq u * normSq v) := by
  rw [projector_eq_smul_outer u, projector_eq_smul_outer v,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_outer_mul_outer]
  simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re, div_eq_mul_inv, mul_inv]
  ring

theorem overlap_nonneg (u v : CVec d) :
    0 ≤ (Matrix.trace (projector u * projector v)).re := by
  rw [re_trace_projector_mul]
  exact div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (normSq_nonneg u) (normSq_nonneg v))

theorem overlap_le_one (u v : CVec d) :
    (Matrix.trace (projector u * projector v)).re ≤ 1 := by
  rw [re_trace_projector_mul]
  by_cases hu : u = 0
  · simp [hu, normSq, hermitianProduct]
  by_cases hv : v = 0
  · simp [hv, normSq, hermitianProduct]
  apply (div_le_one (mul_pos (normSq_pos u hu) (normSq_pos v hv))).mpr
  exact normSq_hermitianProduct_le u v

theorem norm_projector_apply_le_one (u : CVec d) (i j : Fin d) :
    ‖projector u i j‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu, projector]
  have hn : 0 < normSq u := normSq_pos u hu
  have hi := normSq_apply_le u i
  have hj := normSq_apply_le u j
  rw [Complex.normSq_eq_norm_sq] at hi hj
  have hp : ‖u i‖ * ‖u j‖ ≤ normSq u := by
    nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
  simpa [projector, norm_div, norm_mul, Complex.norm_real, abs_of_pos hn] using
    (div_le_one hn).mpr hp

section Measurability

variable {X : Type*} [MeasurableSpace X] {G : X → CVec d}

theorem measurable_normSq (hG : Measurable G) : Measurable (fun x => normSq (G x)) := by
  apply Finset.measurable_sum
  intro i _
  exact Complex.continuous_normSq.measurable.comp ((measurable_pi_apply i).comp hG)

theorem measurable_projector_apply (hG : Measurable G) (i j : Fin d) :
    Measurable (fun x => projector (G x) i j) := by
  have hi : Measurable (fun x => G x i) := (measurable_pi_apply i).comp hG
  have hj : Measurable (fun x => conj (G x j)) :=
    continuous_star.measurable.comp ((measurable_pi_apply j).comp hG)
  exact (hi.mul hj).div (Complex.continuous_ofReal.measurable.comp (measurable_normSq hG))

/-- Measurable homogeneous coordinates give integrable projector entries on
every finite measure space. The zero extension is also bounded. -/
theorem integrable_projector_apply (μ : Measure X) [IsFiniteMeasure μ]
    (hG : Measurable G) (i j : Fin d) :
    Integrable (fun x => projector (G x) i j) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_projector_apply hG i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => norm_projector_apply_le_one (G x) i j

end Measurability

end
end SedenionicHopf.ProjectiveProjector
