import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Antipodal quotients and their homeomorphisms

We identify a point with its negative using the relation `x = y ∨ x = -y`.
The quotient carries Mathlib's standard quotient topology, coinduced by its
quotient map. An odd homeomorphism descends to a homeomorphism of these
quotients.

`RealProjectiveSpace n` is explicitly the standard unit sphere in
`EuclideanSpace ℝ (Fin (n + 1))` modulo the antipodal relation. We do not
introduce a topology on Mathlib's algebraic `Projectivization` or assert a
comparison with that separate representation.
-/

namespace SedenionicHopf
namespace AntipodalQuotient

variable (X : Type*) [InvolutiveNeg X]

/-- The equivalence relation identifying a point with its negative. -/
def setoid : Setoid X where
  r x y := x = y ∨ x = -y
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa using (congrArg Neg.neg h).symm)
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inl (by rw [hxy, hyz, neg_neg]) }

/-- The antipodal quotient. Its topology is the standard quotient topology. -/
abbrev Space := Quotient (setoid X)

variable {X}

/-- Send a point to its antipodal equivalence class. -/
def mk (x : X) : Space X := Quotient.mk (setoid X) x

theorem mk_surjective : Function.Surjective (mk (X := X)) := by
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact ⟨x, rfl⟩

/-- Equality in the quotient has exactly the intended two possibilities. -/
theorem mk_eq_mk_iff (x y : X) :
    mk x = mk y ↔ x = y ∨ x = -y := Quotient.eq

@[simp]
theorem mk_neg (x : X) : mk (-x) = mk x :=
  (mk_eq_mk_iff (-x) x).2 (Or.inr rfl)

section Topology

variable [TopologicalSpace X]

/-- The canonical projection is continuous for the quotient topology. -/
theorem continuous_mk : Continuous (mk (X := X)) :=
  continuous_quotient_mk'

/-- The topology used here is precisely the topology of the canonical quotient. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (X := X)) :=
  isQuotientMap_quotient_mk'

variable {Y : Type*} [InvolutiveNeg Y] [TopologicalSpace Y]

/-- The inverse of an odd equivalence is odd. -/
theorem symm_odd (e : X ≃ₜ Y) (hodd : ∀ x, e (-x) = -e x) (y : Y) :
    e.symm (-y) = -e.symm y := by
  apply e.injective
  simp only [e.apply_symm_apply, hodd]

/-- An odd homeomorphism preserves and reflects the antipodal relation. -/
theorem relation_iff (e : X ≃ₜ Y) (hodd : ∀ x, e (-x) = -e x)
    (x y : X) :
    setoid X x y ↔ setoid Y (e x) (e y) := by
  change (x = y ∨ x = -y) ↔ (e x = e y ∨ e x = -e y)
  rw [← hodd y, e.injective.eq_iff, e.injective.eq_iff]

/-- An odd homeomorphism induces a homeomorphism of antipodal quotients.
Both continuity proofs use the actual quotient topologies. -/
def homeomorph (e : X ≃ₜ Y) (hodd : ∀ x, e (-x) = -e x) :
    Space X ≃ₜ Space Y where
  toEquiv := Quotient.congr e.toEquiv (relation_iff e hodd)
  continuous_toFun := e.continuous.quotient_map'
    (fun x y h => (relation_iff e hodd x y).1 h)
  continuous_invFun := e.symm.continuous.quotient_map'
    (fun x y h => (relation_iff e.symm (symm_odd e hodd) x y).1 h)

@[simp]
theorem homeomorph_mk (e : X ≃ₜ Y) (hodd : ∀ x, e (-x) = -e x) (x : X) :
    homeomorph e hodd (mk x) = mk (e x) := rfl

@[simp]
theorem homeomorph_symm_mk (e : X ≃ₜ Y) (hodd : ∀ x, e (-x) = -e x) (y : Y) :
    (homeomorph e hodd).symm (mk y) = mk (e.symm y) := rfl

end Topology

/-- Real projective `n`-space, defined as the standard unit `n`-sphere
with each antipodal pair identified, carrying the quotient topology. -/
abbrev RealProjectiveSpace (n : ℕ) :=
  Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end AntipodalQuotient
end SedenionicHopf
