import SedenionicHopf.WitnessKernels
import SedenionicHopf.SubspaceSphere
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Topological classification of the real observation fibers

The source is the existing coordinate space `JacobianRank.Ambient`, with
its standard product topology. Its default product norm is not the
Euclidean norm used by `IsUnitSource`. We therefore construct an explicit
continuous linear coordinate equivalence and prove its norm identity
before identifying the actual fibers with standard Euclidean spheres.
-/

namespace SedenionicHopf.FiberTopology

open Module JacobianRank FiberPlanes WitnessKernels MatrixWitness

noncomputable section

/-- Euclidean coordinates, retaining the original topology on `Ambient`. -/
def ambientEuclideanEquiv : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 16) :=
  (coordEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).symm).toContinuousLinearEquiv

/-- The Euclidean coordinate norm is exactly the source norm of the paper. -/
theorem ambientEuclidean_norm_sq (x : Ambient) :
    ‖ambientEuclideanEquiv x‖ ^ 2 = sourceSq (unpack16 x) := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    coordinates_sq (unpack16 x)

/-- The source sphere uses the Euclidean norm, not the product max norm. -/
theorem isUnitSource_iff_euclidean_norm (x : Ambient) :
    IsUnitSource (unpack16 x) ↔ ‖ambientEuclideanEquiv x‖ = 1 := by
  unfold IsUnitSource
  rw [← ambientEuclidean_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg (ambientEuclideanEquiv x)]
  · intro h
    rw [h]
    norm_num

theorem isUnitSource_iff_euclidean_sphere (x : Ambient) :
    IsUnitSource (unpack16 x) ↔
      ambientEuclideanEquiv x ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 16)) 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using
    isUnitSource_iff_euclidean_norm x

theorem unitSource_neg (x : Ambient) (hx : IsUnitSource (unpack16 x)) :
    IsUnitSource (unpack16 (-x)) := by
  apply (isUnitSource_iff_euclidean_norm (-x)).mpr
  simpa only [map_neg, norm_neg] using
    (isUnitSource_iff_euclidean_norm x).mp hx

/-- Coordinate negation is precisely the source sign change in the paper. -/
theorem unpack16_neg (x : Ambient) :
    unpack16 (-x) = negState (unpack16 x) := by
  apply State.ext
  · rfl
  · rfl
  · apply Vec7.ext <;> simp [unpack16, unpack7, negState, Vec7.scale]
  · apply Vec7.ext <;> simp [unpack16, unpack7, negState, Vec7.scale]

instance unitInInvolutiveNeg (W : Submodule ℝ Ambient) :
    InvolutiveNeg (unitIn W) where
  neg x := ⟨-x.val, W.neg_mem x.property.1, unitSource_neg x.val x.property.2⟩
  neg_neg x := Subtype.ext (neg_neg x.val)

@[simp] theorem coe_neg_unitIn (W : Submodule ℝ Ambient) (x : unitIn W) :
    ((-x : unitIn W) : Ambient) = -(x : Ambient) := rfl

instance unitInContinuousNeg (W : Submodule ℝ Ambient) :
    ContinuousNeg (unitIn W) where
  continuous_neg := continuous_subtype_val.neg.subtype_mk _

/-- Antipodal symmetry of the literal observation fiber. -/
instance fiberInvolutiveNeg (s : State) : InvolutiveNeg (fiber s) where
  neg x := ⟨-x.val, unitSource_neg x.val x.property.1, by
    apply fourier_sameTriple
    rw [unpack16_neg, fourier_neg]
    exact sameTriple_fourier x.property.2⟩
  neg_neg x := Subtype.ext (neg_neg x.val)

@[simp] theorem coe_neg_fiber (s : State) (x : fiber s) :
    ((-x : fiber s) : Ambient) = -(x : Ambient) := rfl

instance fiberContinuousNeg (s : State) : ContinuousNeg (fiber s) where
  continuous_neg := continuous_subtype_val.neg.subtype_mk _

/-- The image of a source subspace in Euclidean coordinates. -/
def euclideanSubspace (W : Submodule ℝ Ambient) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 16)) :=
  W.map ambientEuclideanEquiv.toLinearMap

theorem mem_euclideanSubspace (W : Submodule ℝ Ambient) (x : Ambient) :
    ambientEuclideanEquiv x ∈ euclideanSubspace W ↔ x ∈ W := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ambientEuclideanEquiv.injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem euclideanSubspace_finrank (W : Submodule ℝ Ambient) :
    finrank ℝ (euclideanSubspace W) = finrank ℝ W :=
  ambientEuclideanEquiv.toLinearEquiv.finrank_map_eq W

/-- Restriction of the actual coordinate homeomorphism to a source unit plane. -/
def unitInEuclideanHomeomorph (W : Submodule ℝ Ambient) :
    unitIn W ≃ₜ SubspaceSphere.unitSphere (euclideanSubspace W) :=
  ambientEuclideanEquiv.toHomeomorph.subtype (by
    intro x
    change (x ∈ W ∧ IsUnitSource (unpack16 x)) ↔
      (ambientEuclideanEquiv x ∈ euclideanSubspace W ∧
        ‖ambientEuclideanEquiv x‖ = 1)
    rw [mem_euclideanSubspace, isUnitSource_iff_euclidean_norm])

@[simp] theorem unitInEuclideanHomeomorph_neg (W : Submodule ℝ Ambient)
    (x : unitIn W) :
    unitInEuclideanHomeomorph W (-x) = -(unitInEuclideanHomeomorph W x) := by
  apply Subtype.ext
  exact map_neg ambientEuclideanEquiv x.val

/-- Every source unit plane of dimension `k` is a standard `(k-1)`-sphere. -/
def unitInHomeomorphSphere (W : Submodule ℝ Ambient) (k : ℕ)
    (hd : finrank ℝ W = k) :
    unitIn W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  (unitInEuclideanHomeomorph W).trans
    (SubspaceSphere.sphereHomeomorphOfFinrank (euclideanSubspace W) k
      ((euclideanSubspace_finrank W).trans hd))

@[simp] theorem unitInHomeomorphSphere_neg (W : Submodule ℝ Ambient) (k : ℕ)
    (hd : finrank ℝ W = k) (x : unitIn W) :
    unitInHomeomorphSphere W k hd (-x) = -(unitInHomeomorphSphere W k hd x) := by
  simp only [unitInHomeomorphSphere, Homeomorph.trans_apply,
    unitInEuclideanHomeomorph_neg, SubspaceSphere.sphereHomeomorphOfFinrank_neg]

/-- A standard sphere of topological dimension `n`. -/
abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The observation fiber is the unit sphere of its witness kernel. -/
def fiberKernelHomeomorph (s : State) (hs : IsUnitSource s) :
    fiber s ≃ₜ unitIn (ambientKernel (W3 s)) :=
  Homeomorph.setCongr (triple_unit_kernel s hs).symm

@[simp] theorem fiberKernelHomeomorph_neg (s : State) (hs : IsUnitSource s)
    (x : fiber s) :
    fiberKernelHomeomorph s hs (-x) = -(fiberKernelHomeomorph s hs x) :=
  Subtype.ext rfl

/-- Uniform construction from the already proved real kernel dimension. -/
def fiberHomeomorphSphere (s : State) (hs : IsUnitSource s) (k : ℕ)
    (hd : finrank ℝ (realKernel (W3 s)) = k) :
    fiber s ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  (fiberKernelHomeomorph s hs).trans
    (unitInHomeomorphSphere (ambientKernel (W3 s)) k
      ((kernel_dim_coordinate (W3 s)).trans hd))

@[simp] theorem fiberHomeomorphSphere_neg (s : State) (hs : IsUnitSource s) (k : ℕ)
    (hd : finrank ℝ (realKernel (W3 s)) = k) (x : fiber s) :
    fiberHomeomorphSphere s hs k hd (-x) = -(fiberHomeomorphSphere s hs k hd x) := by
  simp only [fiberHomeomorphSphere, Homeomorph.trans_apply,
    fiberKernelHomeomorph_neg, unitInHomeomorphSphere_neg]

/-- The regular real fiber is homeomorphic to `S⁰`. -/
def regularFiberHomeomorph (s : State) (hs : IsUnitSource s) (ha : 0 < A s) :
    fiber s ≃ₜ Sphere 0 :=
  fiberHomeomorphSphere s hs 1 (triple_real_dim_regular s hs ha)

@[simp] theorem regularFiberHomeomorph_neg (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) (x : fiber s) :
    regularFiberHomeomorph s hs ha (-x) = -(regularFiberHomeomorph s hs ha x) :=
  fiberHomeomorphSphere_neg s hs 1 (triple_real_dim_regular s hs ha) x

/-- The noncollinear critical real fiber is homeomorphic to `S⁵`. -/
def noncollinearFiberHomeomorph (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v ≠ Vec7.zero) :
    fiber s ≃ₜ Sphere 5 :=
  fiberHomeomorphSphere s hs 6 (triple_real_dim_noncollinear s hs ha hw)

@[simp] theorem noncollinearFiberHomeomorph_neg (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v ≠ Vec7.zero) (x : fiber s) :
    noncollinearFiberHomeomorph s hs ha hw (-x) =
      -(noncollinearFiberHomeomorph s hs ha hw x) :=
  fiberHomeomorphSphere_neg s hs 6 (triple_real_dim_noncollinear s hs ha hw) x

/-- The collinear critical real fiber is homeomorphic to `S⁶`. -/
def collinearFiberHomeomorph (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v = Vec7.zero) :
    fiber s ≃ₜ Sphere 6 :=
  fiberHomeomorphSphere s hs 7 (triple_real_dim_collinear s hs ha hw)

@[simp] theorem collinearFiberHomeomorph_neg (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v = Vec7.zero) (x : fiber s) :
    collinearFiberHomeomorph s hs ha hw (-x) =
      -(collinearFiberHomeomorph s hs ha hw x) :=
  fiberHomeomorphSphere_neg s hs 7 (triple_real_dim_collinear s hs ha hw) x

end
end SedenionicHopf.FiberTopology
