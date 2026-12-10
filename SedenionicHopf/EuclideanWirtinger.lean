import SedenionicHopf.MixedComplexHessian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean coordinate slices of the actual complex covector

The coordinate presentation used by the iterated Cauchy integral is
transported through the standard continuous linear equivalence. Bounds
on the covector itself retain the complex Euclidean operator norm.
-/

namespace SedenionicHopf.EuclideanWirtinger

open Complex Metric Set
open WirtingerCovector MixedComplexHessian

noncomputable section

abbrev Source (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The actual complex covector, presented as a function of coordinates.
Its values still act on the original Euclidean source space. -/
def coordinateCovector {n : ℕ} (v : Source n → ℝ) (x : Fin n → ℂ) :
    Source n →L[ℂ] ℂ :=
  covector v ((EuclideanSpace.equiv (Fin n) ℂ).symm x)

/-- Coordinate replacement is an actual affine complex line in the
Euclidean space, with the corresponding unit coordinate direction. -/
theorem equiv_symm_update {n : ℕ} (x : Fin n → ℂ) (j : Fin n) (ζ : ℂ) :
    (EuclideanSpace.equiv (Fin n) ℂ).symm (Function.update x j ζ) =
      (EuclideanSpace.equiv (Fin n) ℂ).symm x -
        x j • EuclideanSpace.single j (1 : ℂ) + ζ • EuclideanSpace.single j (1 : ℂ) := by
  ext k
  change Function.update x j ζ k = x k - x j * (EuclideanSpace.single j (1 : ℂ)) k +
    ζ * (EuclideanSpace.single j (1 : ℂ)) k
  by_cases hk : k = j
  · subst k
    simp [EuclideanSpace.single_apply]
  · simp [EuclideanSpace.single_apply, hk, Function.update_of_ne hk]

/-- `C²` real regularity on the Euclidean source gives `C¹` regularity
of its actual complex covector in the coordinate presentation. -/
theorem contDiffOn_coordinateCovector {n : ℕ} {v : Source n → ℝ} {U : Set (Source n)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (coordinateCovector v)
      ((EuclideanSpace.equiv (Fin n) ℂ).symm ⁻¹' U) := by
  let e := (EuclideanSpace.equiv (Fin n) ℂ).symm
  have he : ContDiff ℝ 1 e :=
    ((e : (Fin n → ℂ) →L[ℂ] Source n).restrictScalars ℝ).contDiff
  exact (contDiffOn_covector hU hv).comp he.contDiffOn (fun _ hx => hx)

/-- The coordinate antiholomorphic derivative is the actual mixed Hessian
in the unit coordinate direction, as an equality after every evaluation. -/
theorem barDerivative_coordinateCovector_apply {n : ℕ} {v : Source n → ℝ}
    {x : Fin n → ℂ} (hv : ContDiffAt ℝ 2 v ((EuclideanSpace.equiv (Fin n) ℂ).symm x))
    (j : Fin n) (w : Source n) :
    CauchyProjectionError.barDerivative
        (fun ζ : ℂ => coordinateCovector v (Function.update x j ζ)) (x j) w =
      mixedHessian v ((EuclideanSpace.equiv (Fin n) ℂ).symm x)
        (EuclideanSpace.single j (1 : ℂ)) w := by
  let b := (EuclideanSpace.equiv (Fin n) ℂ).symm x -
    x j • EuclideanSpace.single j (1 : ℂ)
  have hpoint : b + x j • EuclideanSpace.single j (1 : ℂ) =
      (EuclideanSpace.equiv (Fin n) ℂ).symm x := sub_add_cancel _ _
  have hfun : (fun ζ : ℂ => coordinateCovector v (Function.update x j ζ)) =
      (fun ζ : ℂ => covector v (b + ζ • EuclideanSpace.single j (1 : ℂ))) := by
    funext ζ
    unfold coordinateCovector
    rw [equiv_symm_update]
  rw [hfun]
  simpa only [hpoint] using barDerivative_affine_line_covector_apply
    (x := b) (u := EuclideanSpace.single j (1 : ℂ)) (z := x j)
    (by simpa only [hpoint] using hv) w

/-- A bound on the actual mixed Hessian gives exactly the coordinate
derivative bound required by the finite Cauchy iteration. -/
theorem norm_barDerivative_coordinateCovector_le {n : ℕ} {v : Source n → ℝ}
    {x : Fin n → ℂ} (hv : ContDiffAt ℝ 2 v ((EuclideanSpace.equiv (Fin n) ℂ).symm x))
    (j : Fin n) {η : ℝ} (hη : 0 ≤ η)
    (hH : ∀ w : Source n,
      ‖mixedHessian v ((EuclideanSpace.equiv (Fin n) ℂ).symm x)
        (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ η * ‖w‖) :
    ‖CauchyProjectionError.barDerivative
      (fun ζ : ℂ => coordinateCovector v (Function.update x j ζ)) (x j)‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ hη
  intro w
  rw [barDerivative_coordinateCovector_apply hv j w]
  exact hH w

/-- Every coordinate is bounded by the original Euclidean norm. -/
theorem norm_coordinate_le {n : ℕ} (x : Source n) (j : Fin n) :
    ‖(EuclideanSpace.equiv (Fin n) ℂ) x j‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x j

end
end SedenionicHopf.EuclideanWirtinger
