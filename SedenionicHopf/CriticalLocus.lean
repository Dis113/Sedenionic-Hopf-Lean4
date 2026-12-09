import SedenionicHopf.FiberObservation
import SedenionicHopf.FiberTopology

/-!
# The critical source locus is a thirteen-sphere

The critical locus is defined using the rank of the actual tangent
Frechet derivative of the marked observation.  It is exactly the unit
sphere of the fourteen-dimensional imaginary-pair plane, in the existing
source topology.  This establishes the source-locus assertion of
Corollary 3.2 of v4.13; it makes no assertion about the critical image.
-/

namespace SedenionicHopf.CriticalLocus

open Module JacobianRank FiberPlanes FiberTopology AnalyticDerivative

noncomputable section

/-- The explicit imaginary-pair plane: both scalar coordinates vanish. -/
def criticalPlane : Submodule ℝ Ambient where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by change x.1 + y.1 = 0; rw [hx.1, hy.1, zero_add],
      by change x.2.1 + y.2.1 = 0; rw [hx.2, hy.2, zero_add]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨by change a * x.1 = 0; rw [hx.1, mul_zero],
      by change a * x.2.1 = 0; rw [hx.2, mul_zero]⟩

@[simp] theorem mem_criticalPlane (x : Ambient) :
    x ∈ criticalPlane ↔ x.1 = 0 ∧ x.2.1 = 0 := Iff.rfl

/-- Forgetting the two zero scalar coordinates is a linear equivalence. -/
def criticalPlaneEquiv : criticalPlane ≃ₗ[ℝ] (V7 × V7) where
  toFun x := x.val.2.2
  invFun x := ⟨(0, 0, x), rfl, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact x.property.1.symm
    · apply Prod.ext
      · exact x.property.2.symm
      · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem criticalPlane_finrank : finrank ℝ criticalPlane = 14 := by
  rw [criticalPlaneEquiv.finrank_eq, Module.finrank_prod, dim7]

/-- On the unit source, rank loss occurs exactly on the scalar-zero plane. -/
theorem rankF_lt_15_iff_A_eq_zero (s : State) (hs : IsUnitSource s) :
    rankF s < 15 ↔ A s = 0 := by
  constructor
  · intro h
    by_contra ha
    have hpos : 0 < A s := lt_of_le_of_ne (A_nonneg s) (Ne.symm ha)
    have hr := rankF_regular s hs hpos
    omega
  · intro ha
    by_cases hw : Vec7.cross s.u s.v = Vec7.zero
    · rw [rankF_collinear s hs ha hw]
      decide
    · rw [rankF_noncollinear s hs ha hw]
      decide

theorem mem_criticalPlane_iff_A_eq_zero (x : Ambient) :
    x ∈ criticalPlane ↔ A (unpack16 x) = 0 := by
  constructor
  · rintro ⟨ha, hb⟩
    simp [A, unpack16, ha, hb]
  · intro ha
    exact scalar_zero (unpack16 x) ha

/-- The critical points of the actual observation on the unit source. -/
def criticalLocus : Set Ambient :=
  {x | IsUnitSource (unpack16 x) ∧ rankF (unpack16 x) < 15}

theorem criticalLocus_eq_unitIn : criticalLocus = unitIn criticalPlane := by
  ext x
  change (IsUnitSource (unpack16 x) ∧ rankF (unpack16 x) < 15) ↔
    (x ∈ criticalPlane ∧ IsUnitSource (unpack16 x))
  rw [mem_criticalPlane_iff_A_eq_zero]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨(rankF_lt_15_iff_A_eq_zero (unpack16 x) hx).mp hr, hx⟩
  · rintro ⟨ha, hx⟩
    exact ⟨hx, (rankF_lt_15_iff_A_eq_zero (unpack16 x) hx).mpr ha⟩

/-- The actual critical source locus, with its inherited topology, is `S¹³`. -/
def criticalLocusHomeomorph : criticalLocus ≃ₜ Sphere 13 :=
  (Homeomorph.setCongr criticalLocus_eq_unitIn).trans
    (unitInHomeomorphSphere criticalPlane 14 criticalPlane_finrank)

end

end SedenionicHopf.CriticalLocus
