import SedenionicHopf.EuclideanWirtinger
import SedenionicHopf.CauchyPolydisk

/-!
# Constructing a controlled approximation to the actual complex covector

This module applies the literal finite iteration of Cauchy boundary
integrals to the actual Wirtinger covector. The error is derived from
the actual mixed Hessian, in the original Euclidean operator norm.
-/

namespace SedenionicHopf.ProjectedCovector

open Complex Metric Set
open WirtingerCovector MixedComplexHessian EuclideanWirtinger

noncomputable section

/-- A closed coordinate polydisk in the standard Euclidean source space. -/
def euclideanClosedPolydisk (n : ℕ) (R : ℝ) : Set (Source n) :=
  {x | ∀ j, ‖(EuclideanSpace.equiv (Fin n) ℂ) x j‖ ≤ R}

/-- The coordinate equivalence identifies the literal closed polydisks. -/
theorem equiv_symm_mem_closedPolydisk_iff {n : ℕ} {R : ℝ} (x : Fin n → ℂ) :
    (EuclideanSpace.equiv (Fin n) ℂ).symm x ∈ euclideanClosedPolydisk n R ↔
      x ∈ CauchyPolydisk.closedPolydisk n R := by
  simp [euclideanClosedPolydisk, CauchyPolydisk.closedPolydisk]

/-- The Euclidean ball of radius `R` lies in the coordinate polydisk of radius `R`. -/
theorem ball_subset_closedPolydisk (n : ℕ) (R : ℝ) :
    ball (0 : Source n) R ⊆ euclideanClosedPolydisk n R := by
  intro x hx j
  exact (norm_coordinate_le x j).trans (mem_ball_zero_iff.mp hx).le

theorem euclideanClosedPolydisk_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    euclideanClosedPolydisk n r ⊆ euclideanClosedPolydisk n R :=
  fun _ hx j => (hx j).trans h

/-- The approximating covector is the actual radius-`2R` boundary Cauchy
projection in every coordinate. -/
def projectedCovector (n : ℕ) (R : ℝ) (v : Source n → ℝ) :
    Source n → Source n →L[ℂ] ℂ :=
  CauchyPolydisk.euclideanProjection n (2 * R) (covector v)

/-- A small actual mixed Hessian gives a controlled approximation of the
actual covector. The approximation is explicitly constructed by Cauchy
integrals; no holomorphic approximation is supplied as a hypothesis. -/
theorem norm_projectedCovector_sub_le (n : ℕ) {U : Set (Source n)}
    (hU : IsOpen U) {v : Source n → ℝ} (hv : ContDiffOn ℝ 2 v U)
    {R η : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U)
    (hη : 0 ≤ η)
    (hH : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ j : Fin n, ∀ w : Source n,
      ‖mixedHessian v x (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ η * ‖w‖)
    {z : Source n} (hz : z ∈ euclideanClosedPolydisk n R) :
    ‖projectedCovector n R v z - covector v z‖ ≤
      4 * R * ((2 : ℝ) ^ n - 1) * η := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  have hP : CauchyPolydisk.closedPolydisk n (2 * R) ⊆ e.symm ⁻¹' U := by
    intro x hx
    exact hpoly ((equiv_symm_mem_closedPolydisk_iff x).mpr hx)
  have hbar : ∀ x ∈ CauchyPolydisk.closedPolydisk n (2 * R), ∀ j : Fin n,
      ‖CauchyProjectionError.barDerivative
        (fun ζ : ℂ => coordinateCovector v (Function.update x j ζ)) (x j)‖ ≤ η := by
    intro x hx j
    have hxE := (equiv_symm_mem_closedPolydisk_iff x).mpr hx
    exact norm_barDerivative_coordinateCovector_le
      ((hv _ (hpoly hxE)).contDiffAt (hU.mem_nhds (hpoly hxE))) j hη
      (hH _ hxE j)
  have hb := CauchyPolydisk.norm_projection_two_mul_sub_le n
    (hU.preimage e.symm.continuous) (contDiffOn_coordinateCovector hU hv)
    hR hP hbar (z := e z) hz
  simpa only [projectedCovector, CauchyPolydisk.euclideanProjection,
    coordinateCovector, ContinuousLinearEquiv.symm_apply_apply] using hb

/-- The same approximation on the Euclidean ball, in the order required
by the radial gauge estimate. -/
theorem norm_covector_sub_projectedCovector_le (n : ℕ) {U : Set (Source n)}
    (hU : IsOpen U) {v : Source n → ℝ} (hv : ContDiffOn ℝ 2 v U)
    {R η : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U)
    (hη : 0 ≤ η)
    (hH : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ j : Fin n, ∀ w : Source n,
      ‖mixedHessian v x (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ η * ‖w‖)
    {z : Source n} (hz : z ∈ ball 0 R) :
    ‖covector v z - projectedCovector n R v z‖ ≤
      4 * R * ((2 : ℝ) ^ n - 1) * η := by
  rw [norm_sub_rev]
  exact norm_projectedCovector_sub_le n hU hv hR hpoly hη hH
    (ball_subset_closedPolydisk n R hz)

end
end SedenionicHopf.ProjectedCovector
