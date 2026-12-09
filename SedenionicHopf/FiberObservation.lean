import SedenionicHopf.AnalyticDerivative
import SedenionicHopf.FiberPlanes

/-!
# Fibers of the actual continuous joint observation

The source is the existing real coordinate space `JacobianRank.Ambient`,
with its standard product topology.  Its unit-source subset is defined
by the Euclidean coordinate sum of squares already used in `FiberPlanes`.
This module identifies the previously classified fibers with level sets
of the actual continuous observation and matches the axis conditions in
Theorem 3.1 of v4.13.  It assigns no new topology to the source or fibers.
-/

namespace SedenionicHopf.FiberObservation

open JacobianRank FiberPlanes AnalyticDerivative

noncomputable section

-- The existing observation has nested products of 27 real coordinates.
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The marked triple of the manuscript is continuous in the actual real
source coordinates.  Continuity follows from its proved Frechet derivative. -/
theorem continuous_jointObservation : Continuous (observe marked) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_observe marked x).continuousAt

/-- The algebraically classified fiber is exactly the unit-source level
set of the continuous marked observation, with its inherited topology. -/
theorem fiber_eq_observation_preimage (s : State) :
    fiber s = {x : Ambient |
      IsUnitSource (unpack16 x) ∧
        observe marked x = observe marked (pack16 s)} := by
  ext x
  change (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x)) ↔
    (IsUnitSource (unpack16 x) ∧
      observe marked x = observe marked (pack16 s))
  apply and_congr_right
  intro _
  simp only [observe, fourierMap, unpack_pack16]
  exact (marked_fibers s (unpack16 x)).symm.trans eq_comm

/-- The paper's vanishing axis condition is exactly vanishing of the
explicit seven-dimensional octonionic cross product. -/
theorem z_eq_zero_iff_cross_eq_zero (s : State) :
    z s = Vec7.zero ↔ Vec7.cross s.u s.v = Vec7.zero := by
  have hzero : Vec7.scale (-2) Vec7.zero = Vec7.zero := by
    apply Vec7.ext <;> simp [Vec7.scale, Vec7.zero]
  constructor
  · intro hz
    exact Vec7.scale_inj (by norm_num : (-2 : ℝ) ≠ 0) (hz.trans hzero.symm)
  · intro hw
    rw [z, hw, hzero]

theorem z_ne_zero_iff_cross_ne_zero (s : State) :
    z s ≠ Vec7.zero ↔ Vec7.cross s.u s.v ≠ Vec7.zero :=
  not_congr (z_eq_zero_iff_cross_eq_zero s)

end

end SedenionicHopf.FiberObservation
