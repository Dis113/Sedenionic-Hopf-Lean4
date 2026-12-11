import SedenionicHopf.Tube
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-one change of scale along a unit direction
-/

namespace SedenionicHopf.TubeScale

open EuclideanWirtinger HopfCapChart
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {θ : Source n} {a : ℝ}

/-- Only the longitudinal coordinate is dilated. -/
def dilate (θ : Source n) (a : ℝ) : Source n →ₗ[ℝ] Source n :=
  LinearMap.id + (LinearMap.toSpanSingleton ℝ (Source n) ((a - 1) • θ)).comp
    (innerSL ℝ θ).toLinearMap

theorem apply (θ : Source n) (a : ℝ) (x : Source n) :
    dilate θ a x = (a * ⟪x,θ⟫) • θ + transverse θ x := by
  change x + ⟪θ,x⟫ • (a - 1 : ℝ) • θ = _
  rw [transverse,real_inner_comm θ x]
  module

private theorem swap (f : ℝ →ₗ[ℝ] Source n) (g : Source n →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + f.comp g) = LinearMap.det (LinearMap.id + g.comp f) := by
  let b := Module.finBasis ℝ (Source n)
  let c := Module.finBasis ℝ ℝ
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c, Matrix.det_one_add_mul_comm]

theorem det (hθ : ‖θ‖ = 1) (a : ℝ) : LinearMap.det (dilate θ a) = a := by
  rw [dilate, swap, LinearMap.det_ring]
  change 1 + ⟪θ, (1 : ℝ) • (a - 1 : ℝ) • θ⟫ = a
  rw [one_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,hθ]
  ring

theorem injective (hθ : ‖θ‖ = 1) (ha : 0 < a) : Function.Injective (dilate θ a) :=
  ((dilate θ a).equivOfDetNeZero (by rw [det hθ]; exact ha.ne')).injective

end
end SedenionicHopf.TubeScale
