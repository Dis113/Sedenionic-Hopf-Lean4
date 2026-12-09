import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Unit spheres of finite-dimensional real subspaces

A real subspace, with its inherited topology, has a unit sphere homeomorphic
to the standard Euclidean sphere of its dimension. The construction uses an
orthonormal basis, so both forward and inverse maps preserve the norm.
The ambient-subtype presentation is included for applications to actual
fibers given by a subspace condition and the unit-norm equation.
-/

namespace SedenionicHopf.SubspaceSphere

open Module

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The unit sphere of a subspace as a subset of its original ambient space. -/
abbrev unitSphere (K : Submodule ℝ E) := {x : E // x ∈ K ∧ ‖x‖ = 1}

/-- Antipodal negation inherited from the ambient vector space. -/
instance unitSphereInvolutiveNeg (K : Submodule ℝ E) : InvolutiveNeg (unitSphere K) where
  neg x := ⟨-x.val, K.neg_mem x.property.1, by
    simpa only [norm_neg] using x.property.2⟩
  neg_neg x := by
    apply Subtype.ext
    exact neg_neg x.val

@[simp] theorem coe_neg_unitSphere (K : Submodule ℝ E) (x : unitSphere K) :
    (-x).val = -x.val := rfl

/-- The antipodal map is continuous for the inherited subspace topology. -/
instance unitSphereContinuousNeg (K : Submodule ℝ E) : ContinuousNeg (unitSphere K) where
  continuous_neg := by
    exact (continuous_neg.comp continuous_subtype_val).subtype_mk _

/-- Passing between the ambient subtype and the sphere in the subspace does
not change the topology. -/
def ambientSphereHomeomorph (K : Submodule ℝ E) :
    unitSphere K ≃ₜ Metric.sphere (0 : K) 1 where
  toFun x := ⟨⟨x.val, x.property.1⟩, by
    simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
      using x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, by
    simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
      using x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem ambientSphereHomeomorph_coe (K : Submodule ℝ E) (x : unitSphere K) :
    (ambientSphereHomeomorph K x).val.val = x.val := rfl

@[simp] theorem ambientSphereHomeomorph_neg (K : Submodule ℝ E) (x : unitSphere K) :
    ambientSphereHomeomorph K (-x) = -(ambientSphereHomeomorph K x) := rfl

/-- Restricting a linear isometric equivalence to unit spheres gives a
homeomorphism of their inherited topologies. -/
def linearIsometrySphereHomeomorph (e : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 :=
  e.toHomeomorph.subtype (by
    intro x
    change x ∈ Metric.sphere (0 : E) 1 ↔ e x ∈ Metric.sphere (0 : F) 1
    simp only [Metric.mem_sphere, dist_zero_right, e.norm_map])

@[simp] theorem linearIsometrySphereHomeomorph_neg (e : E ≃ₗᵢ[ℝ] F)
    (x : Metric.sphere (0 : E) 1) :
    linearIsometrySphereHomeomorph e (-x) = -(linearIsometrySphereHomeomorph e x) := by
  apply Subtype.ext
  change e (-x.val) = -e x.val
  exact e.map_neg x.val

variable [FiniteDimensional ℝ E]

/-- Coordinates in an orthonormal basis identify the intrinsic subspace
sphere with the standard Euclidean sphere. -/
def intrinsicSphereHomeomorph (K : Submodule ℝ E) :
    Metric.sphere (0 : K) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))) 1 :=
  linearIsometrySphereHomeomorph (stdOrthonormalBasis ℝ K).repr

/-- The ambient unit sphere of `K` is homeomorphic to the standard sphere in
Euclidean space of dimension `finrank ℝ K`. -/
def sphereHomeomorph (K : Submodule ℝ E) :
    unitSphere K ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ K))) 1 :=
  (ambientSphereHomeomorph K).trans (intrinsicSphereHomeomorph K)

@[simp] theorem sphereHomeomorph_apply_coe (K : Submodule ℝ E) (x : unitSphere K) :
    (sphereHomeomorph K x).val =
      (stdOrthonormalBasis ℝ K).repr ⟨x.val, x.property.1⟩ := rfl

@[simp] theorem sphereHomeomorph_neg (K : Submodule ℝ E) (x : unitSphere K) :
    sphereHomeomorph K (-x) = -(sphereHomeomorph K x) := by
  change linearIsometrySphereHomeomorph (stdOrthonormalBasis ℝ K).repr
    (ambientSphereHomeomorph K (-x)) = _
  rw [ambientSphereHomeomorph_neg, linearIsometrySphereHomeomorph_neg]
  rfl

/-- A specified dimension gives a sphere in that specified Euclidean space.
For `k = 1, 6, 7` these are respectively the spheres `S⁰, S⁵, S⁶`. -/
def sphereHomeomorphOfFinrank (K : Submodule ℝ E) (k : ℕ)
    (hk : finrank ℝ K = k) :
    unitSphere K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  (ambientSphereHomeomorph K).trans
    (linearIsometrySphereHomeomorph
      ((stdOrthonormalBasis ℝ K).reindex (finCongr hk)).repr)

@[simp] theorem sphereHomeomorphOfFinrank_neg (K : Submodule ℝ E) (k : ℕ)
    (hk : finrank ℝ K = k) (x : unitSphere K) :
    sphereHomeomorphOfFinrank K k hk (-x) = -(sphereHomeomorphOfFinrank K k hk x) := by
  change linearIsometrySphereHomeomorph
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hk)).repr
    (ambientSphereHomeomorph K (-x)) = _
  rw [ambientSphereHomeomorph_neg, linearIsometrySphereHomeomorph_neg]
  rfl

/-- Existence statement for applications that do not need a chosen basis. -/
theorem nonempty_sphereHomeomorphOfFinrank (K : Submodule ℝ E) (k : ℕ)
    (hk : finrank ℝ K = k) :
    Nonempty (unitSphere K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  ⟨sphereHomeomorphOfFinrank K k hk⟩

end
end SedenionicHopf.SubspaceSphere
