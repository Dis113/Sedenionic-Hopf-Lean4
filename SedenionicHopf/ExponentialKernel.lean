import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The exponential kernel has no finite-dimensional feature representation

The opening argument of Section 20 uses the infinite rank of the polarized
flat kernel. On equally spaced points of any real interval, its matrix is
a Vandermonde matrix with distinct exponential nodes. Hence its rank can
exceed every prescribed target dimension.

This module proves the kernel obstruction itself, including on arbitrarily
small intervals. It does not assume or assert the separate holomorphic
polarization step connecting a diagonal projective metric to that kernel.
-/

namespace SedenionicHopf.ExponentialKernel

open Matrix
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Restriction of the exponential kernel to an equally spaced real grid. -/
def expMatrix (c : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => (Real.exp (c * (i.val : ℝ) * (j.val : ℝ)) : ℂ)

theorem expMatrix_eq_vandermonde (c : ℝ) (k : ℕ) :
    expMatrix c k =
      Matrix.vandermonde (fun i : Fin k => (Real.exp (c * (i.val : ℝ)) : ℂ)) := by
  ext i j
  change (Real.exp (c * (i.val : ℝ) * (j.val : ℝ)) : ℂ) =
    (Real.exp (c * (i.val : ℝ)) : ℂ) ^ j.val
  calc
    (Real.exp (c * (i.val : ℝ) * (j.val : ℝ)) : ℂ) =
        (Real.exp ((j.val : ℝ) * (c * (i.val : ℝ))) : ℂ) := by
          congr 2
          ring
    _ = (Real.exp (c * (i.val : ℝ)) : ℂ) ^ j.val := by
      rw [Real.exp_nat_mul, Complex.ofReal_pow]

/-- Every finite grid matrix is nonsingular for a nonzero exponent. -/
theorem expMatrix_det_ne_zero (c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    (expMatrix c k).det ≠ 0 := by
  rw [expMatrix_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hr := Real.exp_injective (Complex.ofReal_injective hij)
  have he : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hc hr
  apply Fin.ext
  exact_mod_cast he

theorem expMatrix_rank (c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    (expMatrix c k).rank = k := by
  have hu : IsUnit (expMatrix c k) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (expMatrix_det_ne_zero c hc k))
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit (expMatrix c k) hu

/-- A Gram matrix of vectors in complex dimension `d` cannot realize the
exponential kernel at `d + 1` equally spaced points. -/
theorem expMatrix_not_gram (c : ℝ) (hc : c ≠ 0) (d : ℕ)
    (G : Matrix (Fin (d + 1)) (Fin d) ℂ) :
    G * G.conjTranspose ≠ expMatrix c (d + 1) := by
  intro he
  have hle : (G * G.conjTranspose).rank ≤ d :=
    (Matrix.rank_mul_le_left G G.conjTranspose).trans (Matrix.rank_le_width G)
  rw [he, expMatrix_rank c hc] at hle
  omega

/-- The obstruction is local: no finite coordinate family realizes the
kernel on any nonempty interval centered at zero. -/
theorem not_finite_exponential_kernel_on_interval (c R : ℝ) (hc : 0 < c)
    (hR : 0 < R) (d : ℕ) :
    ¬ ∃ G : ℝ → Fin d → ℂ,
      ∀ x ∈ Set.Ioo (-R) R, ∀ y ∈ Set.Ioo (-R) R,
        (∑ j, G x j * star (G y j)) = (Real.exp (c * x * y) : ℂ) := by
  rintro ⟨G, hG⟩
  let step : ℝ := R / (d + 1 : ℕ)
  have hd : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hstep : 0 < step := div_pos hR hd
  have hgrid (i : Fin (d + 1)) : step * (i.val : ℝ) ∈ Set.Ioo (-R) R := by
    constructor
    · have hnonneg : 0 ≤ step * (i.val : ℝ) :=
        mul_nonneg hstep.le (Nat.cast_nonneg _)
      linarith
    · have hi : (i.val : ℝ) < (d + 1 : ℕ) := by exact_mod_cast i.isLt
      have h := mul_lt_mul_of_pos_left hi hstep
      simpa only [step, div_mul_cancel₀ _ (ne_of_gt hd)] using h
  let M : Matrix (Fin (d + 1)) (Fin d) ℂ := fun i j => G (step * (i.val : ℝ)) j
  have hcoeff : c * step ^ 2 ≠ 0 := ne_of_gt (mul_pos hc (sq_pos_of_pos hstep))
  apply expMatrix_not_gram (c * step ^ 2) hcoeff d M
  ext i j
  change (∑ l, G (step * (i.val : ℝ)) l * star (G (step * (j.val : ℝ)) l)) =
    (Real.exp (c * step ^ 2 * (i.val : ℝ) * (j.val : ℝ)) : ℂ)
  rw [hG _ (hgrid i) _ (hgrid j)]
  congr 2
  ring

/-- In particular, the polarized Gaussian flat kernel on a complex disk
has no representation by finitely many complex homogeneous coordinates. -/
theorem not_finite_flat_kernel_on_disk (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ G : ℂ → Fin d → ℂ,
      ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ w ∈ Metric.ball (0 : ℂ) R,
        (∑ j, G z j * star (G w j)) = Complex.exp (Real.pi * z * star w) := by
  rintro ⟨G, hG⟩
  apply not_finite_exponential_kernel_on_interval Real.pi R Real.pi_pos hR d
  refine ⟨fun x => G (x : ℂ), ?_⟩
  intro x hx y hy
  have hx' : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_lt] using hx
  have hy' : (y : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_lt] using hy
  have h := hG (x : ℂ) hx' (y : ℂ) hy'
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.star_def,
    Complex.conj_ofReal] using h

/-- Restriction to one coordinate line gives the same obstruction in every
positive complex source dimension, with the usual Euclidean ball. -/
theorem not_finite_flat_kernel_on_ball (n : ℕ) [NeZero n]
    (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ G : EuclideanSpace ℂ (Fin n) → Fin d → ℂ,
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
        (∑ j, G z j * star (G w j)) =
          Complex.exp (Real.pi * ∑ j, z j * star (w j)) := by
  rintro ⟨G, hG⟩
  apply not_finite_flat_kernel_on_disk R hR d
  refine ⟨fun z => G (EuclideanSpace.single (0 : Fin n) z), ?_⟩
  intro z hz w hw
  have hz' : EuclideanSpace.single (0 : Fin n) z ∈
      Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R := by
    simpa only [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_single] using hz
  have hw' : EuclideanSpace.single (0 : Fin n) w ∈
      Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R := by
    simpa only [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_single] using hw
  simpa [EuclideanSpace.single_apply, apply_ite, mul_ite, ite_mul, mul_assoc] using
    hG _ hz' _ hw'

end
end SedenionicHopf.ExponentialKernel
