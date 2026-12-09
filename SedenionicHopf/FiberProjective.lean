import SedenionicHopf.FiberTopology
import SedenionicHopf.AntipodalQuotient
import SedenionicHopf.FiberObservation

/-!
# Projective observation fibers and the three-stratum classification

Each actual real observation fiber carries its inherited topology, and its
antipodal quotient carries the standard quotient topology. The odd sphere
homeomorphisms identify the two critical quotients with real projective
spaces. On the regular stratum, the algebraic antipodal-pair theorem proves
that the quotient is a single point, with an explicit homeomorphism to `PUnit`.

The final classification statements use the manuscript's axis `z` and the
rank of the actual tangent Frechet derivative of the joint observation.
-/

namespace SedenionicHopf.FiberProjective

open JacobianRank FiberPlanes FiberTopology FiberObservation AnalyticDerivative

noncomputable section

/-- The projective fiber is the actual observation fiber modulo its ambient
antipodal action, with the quotient topology. -/
abbrev ProjectiveFiber (s : State) := AntipodalQuotient.Space (fiber s)

/-- The target source itself is a point in its normalized observation fiber. -/
def sourcePoint (s : State) (hs : IsUnitSource s) : fiber s :=
  ⟨pack16 s, by
    change IsUnitSource (unpack16 (pack16 s)) ∧ SameTriple s (unpack16 (pack16 s))
    rw [unpack_pack16]
    exact ⟨hs, rfl, rfl, rfl⟩⟩

private theorem pack_negative_source (s : State) :
    pack16 (negState s) = -pack16 s := by
  simp [pack16, pack7, negState, Vec7.scale]

/-- The regular fiber consists exactly of the source and its antipode.
This uses the original algebraic fiber theorem, not an assumed description
of the projective quotient. -/
theorem regular_fiber_antipodal (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) (x : fiber s) :
    x = sourcePoint s hs ∨ x = -(sourcePoint s hs) := by
  obtain hx | hx := (regular_fiber s (unpack16 x.val) ha).mp x.property.2
  · left
    apply Subtype.ext
    have h := congrArg pack16 hx
    simpa only [pack_unpack16] using h.symm
  · right
    apply Subtype.ext
    change x.val = -pack16 s
    have h : pack16 s = -x.val := by
      simpa only [pack_negative_source, pack_unpack16] using congrArg pack16 hx
    simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- Every regular projective class is the class of the actual target source. -/
theorem regular_projective_eq_source (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) (q : ProjectiveFiber s) :
    q = AntipodalQuotient.mk (sourcePoint s hs) := by
  induction q using Quotient.inductionOn with
  | h x =>
    exact (AntipodalQuotient.mk_eq_mk_iff x (sourcePoint s hs)).mpr
      (regular_fiber_antipodal s hs ha x)

theorem regular_projective_subsingleton (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) : Subsingleton (ProjectiveFiber s) :=
  ⟨fun q r => (regular_projective_eq_source s hs ha q).trans
    (regular_projective_eq_source s hs ha r).symm⟩

/-- The regular projective fiber is an actual one-point topological space.
The inverse selects the class of the normalized source. -/
def regularProjectiveFiberHomeomorph (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) : ProjectiveFiber s ≃ₜ PUnit where
  toFun _ := PUnit.unit
  invFun _ := AntipodalQuotient.mk (sourcePoint s hs)
  left_inv q := (regular_projective_eq_source s hs ha q).symm
  right_inv q := by cases q; rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The noncollinear critical quotient is real projective five-space. -/
def noncollinearProjectiveFiberHomeomorph (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v ≠ Vec7.zero) :
    ProjectiveFiber s ≃ₜ AntipodalQuotient.RealProjectiveSpace 5 :=
  AntipodalQuotient.homeomorph (noncollinearFiberHomeomorph s hs ha hw)
    (fun x => noncollinearFiberHomeomorph_neg s hs ha hw x)

/-- The collinear critical quotient is real projective six-space. -/
def collinearProjectiveFiberHomeomorph (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v = Vec7.zero) :
    ProjectiveFiber s ≃ₜ AntipodalQuotient.RealProjectiveSpace 6 :=
  AntipodalQuotient.homeomorph (collinearFiberHomeomorph s hs ha hw)
    (fun x => collinearFiberHomeomorph_neg s hs ha hw x)

/-- The regular case of the fiber, differential-rank and projective-fiber
classification of Theorem 3.1. -/
theorem regular_fiber_classification (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) :
    Nonempty (fiber s ≃ₜ Sphere 0) ∧ rankF s = 15 ∧
      Nonempty (ProjectiveFiber s ≃ₜ PUnit) :=
  ⟨⟨regularFiberHomeomorph s hs ha⟩, rankF_regular s hs ha,
    ⟨regularProjectiveFiberHomeomorph s hs ha⟩⟩

/-- The noncollinear critical case in the manuscript's `z ≠ 0` notation. -/
theorem noncollinear_fiber_classification (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hz : z s ≠ Vec7.zero) :
    Nonempty (fiber s ≃ₜ Sphere 5) ∧ rankF s = 10 ∧
      Nonempty (ProjectiveFiber s ≃ₜ AntipodalQuotient.RealProjectiveSpace 5) := by
  have hw := (z_ne_zero_iff_cross_ne_zero s).mp hz
  exact ⟨⟨noncollinearFiberHomeomorph s hs ha hw⟩, rankF_noncollinear s hs ha hw,
    ⟨noncollinearProjectiveFiberHomeomorph s hs ha hw⟩⟩

/-- The collinear critical case in the manuscript's `z = 0` notation. -/
theorem collinear_fiber_classification (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hz : z s = Vec7.zero) :
    Nonempty (fiber s ≃ₜ Sphere 6) ∧ rankF s = 9 ∧
      Nonempty (ProjectiveFiber s ≃ₜ AntipodalQuotient.RealProjectiveSpace 6) := by
  have hw := (z_eq_zero_iff_cross_eq_zero s).mp hz
  exact ⟨⟨collinearFiberHomeomorph s hs ha hw⟩, rankF_collinear s hs ha hw,
    ⟨collinearProjectiveFiberHomeomorph s hs ha hw⟩⟩

end
end SedenionicHopf.FiberProjective
