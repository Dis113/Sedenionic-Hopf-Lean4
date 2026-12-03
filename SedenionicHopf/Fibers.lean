import SedenionicHopf.Core

/-!
# The two singular fiber types (Theorem 3.1, algebraic part)

The equations below specify the entire fiber, not just a set of examples.
The topological identification with S⁵ or S⁶ and the differential rank
statements are not asserted in Lean in this module.
-/

namespace SedenionicHopf
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- The four real invariants of an imaginary pair, with the oriented axis. -/
def GramFiber (u0 v0 u v : Vec7) : Prop :=
  Vec7.sq u = Vec7.sq u0 ∧ Vec7.sq v = Vec7.sq v0 ∧ Vec7.dot u v = Vec7.dot u0 v0 ∧ Vec7.cross u v = Vec7.cross u0 v0

/-- The explicit graph of equation (3.2), with denominator |u₀|². -/
def graph (u0 v0 u : Vec7) : Vec7 :=
  Vec7.scale (1 / Vec7.sq u0) (Vec7.sub (Vec7.scale (Vec7.dot u0 v0) u) (Vec7.cross u (Vec7.cross u0 v0)))

/-- The parameter sphere is cut out by |u|²=|u₀|² and u·(u₀×v₀)=0. -/
theorem gram_fiber_graph (u0 v0 u v : Vec7) (hr : Vec7.sq u0 ≠ 0) :
    GramFiber u0 v0 u v ↔
    (Vec7.sq u = Vec7.sq u0 ∧ Vec7.dot u (Vec7.cross u0 v0) = 0 ∧ v = graph u0 v0 u) := by
  constructor
  · rintro ⟨hu,hv,hd,hc⟩
    refine ⟨hu, ?_, ?_⟩
    · rw [← hc]; exact Vec7.dot_cross_left u v
    · have h := Vec7.cross_double u v
      rw [hc, hu, hd] at h
      have he : Vec7.scale (Vec7.sq u0) v =
          Vec7.sub (Vec7.scale (Vec7.dot u0 v0) u) (Vec7.cross u (Vec7.cross u0 v0)) := by
        rw [h]
        apply Vec7.ext <;> simp only [Vec7.sub, Vec7.scale] <;> ring
      exact Vec7.solve_scale hr he
  · rintro ⟨hu,ho,hv⟩
    have hd : Vec7.dot u v = Vec7.dot u0 v0 := by
      rw [hv]
      unfold graph
      rw [Vec7.dot_scale_right, Vec7.dot_sub_right, Vec7.dot_scale_right, Vec7.dot_self, Vec7.dot_cross_left, hu]
      field_simp [hr] <;> ring
    have hc : Vec7.cross u v = Vec7.cross u0 v0 := by
      rw [hv]
      unfold graph
      rw [Vec7.cross_scale_right, Vec7.cross_sub_right, Vec7.cross_scale_right, Vec7.cross_self,
        Vec7.cross_double, ho, hu]
      apply Vec7.ext <;> simp only [Vec7.sub, Vec7.scale, Vec7.zero] <;> field_simp [hr] <;> ring
    have hn := Vec7.cross_norm u v
    rw [hc, hu, hd] at hn
    have hn0 := Vec7.cross_norm u0 v0
    have hh : Vec7.sq u0 * (Vec7.sq v - Vec7.sq v0) = 0 := by linear_combination hn0 - hn
    have hvn : Vec7.sq v = Vec7.sq v0 := by
      rcases mul_eq_zero.mp hh with h | h
      · exact (hr h).elim
      · linarith
    exact ⟨hu,hvn,hd,hc⟩

/-- The case with a nonzero first component and a zero axis: a full sphere
of first components; the second component is forced to be proportional. -/
theorem gram_fiber_collinear (u0 v0 u v : Vec7)
    (hr : Vec7.sq u0 ≠ 0) (hw : Vec7.cross u0 v0 = Vec7.zero) :
    GramFiber u0 v0 u v ↔
    (Vec7.sq u = Vec7.sq u0 ∧ v = Vec7.scale (Vec7.dot u0 v0 / Vec7.sq u0) u) := by
  rw [gram_fiber_graph u0 v0 u v hr, hw, Vec7.dot_zero_right]
  have he : graph u0 v0 u = Vec7.scale (Vec7.dot u0 v0 / Vec7.sq u0) u := by
    unfold graph
    rw [hw, Vec7.cross_zero_right]
    apply Vec7.ext <;> simp only [Vec7.scale, Vec7.sub, Vec7.zero] <;> field_simp [hr] <;> ring
  rw [he]
  constructor
  · rintro ⟨hu,_,hv⟩; exact ⟨hu,hv⟩
  · rintro ⟨hu,hv⟩; exact ⟨hu,rfl,hv⟩

/-- The collinear endpoint where the first component is zero. -/
theorem gram_fiber_first_zero (v0 u v : Vec7) :
    GramFiber Vec7.zero v0 u v ↔ (u = Vec7.zero ∧ Vec7.sq v = Vec7.sq v0) := by
  constructor
  · rintro ⟨hu,hv,_,_⟩
    exact ⟨Vec7.sq_eq_zero (hu.trans Vec7.sq_zero),hv⟩
  · rintro ⟨hu,hv⟩
    subst u
    exact ⟨rfl,hv,(Vec7.dot_zero_left v).trans (Vec7.dot_zero_left v0).symm,
      (Vec7.cross_zero_left v).trans (Vec7.cross_zero_left v0).symm⟩

/-- All singular fibers reduce to the four invariants above. -/
theorem critical_fiber (s s' : State) (hs : IsUnitSource s) (hs' : IsUnitSource s')
    (hA : A s = 0) : SameTriple s s' ↔
    (s'.a = 0 ∧ s'.b = 0 ∧ GramFiber s.u s.v s'.u s'.v) := by
  obtain ⟨ha,hb⟩ := scalar_zero s hA
  constructor
  · intro h
    have hf := sameTriple_fourier h
    have hc : c s = c s' := congrArg Fourier.c hf
    have ht : t s = t s' := congrArg Fourier.t hf
    have hAA := eq_A_of_ct hc ht
    have hA' : A s' = 0 := hAA.symm.trans hA
    obtain ⟨ha',hb'⟩ := scalar_zero s' hA'
    have hd : d s = d s' := congrArg Fourier.d hf
    have hx : xi s = xi s' := congrArg Fourier.xi hf
    have hz : z s = z s' := congrArg Fourier.z hf
    change A s + Vec7.sq s.u + Vec7.sq s.v = 1 at hs
    change A s' + Vec7.sq s'.u + Vec7.sq s'.v = 1 at hs'
    rw [hA] at hs
    rw [hA'] at hs'
    unfold d at hd
    unfold xi at hx
    unfold z at hz
    have hu : Vec7.sq s'.u = Vec7.sq s.u := by linarith
    have hv : Vec7.sq s'.v = Vec7.sq s.v := by linarith
    have hd' : Vec7.dot s'.u s'.v = Vec7.dot s.u s.v := by linarith
    have hz' : Vec7.cross s'.u s'.v = Vec7.cross s.u s.v :=
      (Vec7.scale_inj (by norm_num : (-2 : ℝ) ≠ 0) hz).symm
    exact ⟨ha',hb',hu,hv,hd',hz'⟩
  · rintro ⟨ha',hb',hu,hv,hd,hc⟩
    have hA' : A s' = 0 := by simp [A, ha', hb']
    apply fourier_sameTriple
    apply Fourier.ext
    · simp [fourier, c, ha, hb, ha', hb']
    · simp [fourier, t, ha, hb, ha', hb']
    · change Vec7.sq s.u - Vec7.sq s.v = Vec7.sq s'.u - Vec7.sq s'.v
      rw [hu,hv]
    · change 2 * Vec7.dot s.u s.v = 2 * Vec7.dot s'.u s'.v
      rw [hd]
    · change Vec7.scale (-2) (Vec7.cross s.u s.v) = Vec7.scale (-2) (Vec7.cross s'.u s'.v)
      rw [hc]
    · change p s = p s'; rw [(pq_zero s hA).1,(pq_zero s' hA').1]
    · change q s = q s'; rw [(pq_zero s hA).2,(pq_zero s' hA').2]

/-- Noncollinear critical fiber: a fixed-radius sphere in a hyperplane,
with the second component given by the explicit linear graph. -/
theorem critical_noncollinear (s s' : State)
    (hs : IsUnitSource s) (hs' : IsUnitSource s') (hA : A s = 0)
    (hw : Vec7.cross s.u s.v ≠ Vec7.zero) : SameTriple s s' ↔
    (s'.a = 0 ∧ s'.b = 0 ∧ Vec7.sq s'.u = Vec7.sq s.u ∧
      Vec7.dot s'.u (Vec7.cross s.u s.v) = 0 ∧ s'.v = graph s.u s.v s'.u) := by
  have hr : Vec7.sq s.u ≠ 0 := by
    intro h
    have hu := Vec7.sq_eq_zero h
    exact hw (by rw [hu,Vec7.cross_zero_left])
  rw [critical_fiber s s' hs hs' hA, gram_fiber_graph s.u s.v s'.u s'.v hr]

/-- Collinear critical fiber, including zero of the second component. -/
theorem critical_collinear (s s' : State)
    (hs : IsUnitSource s) (hs' : IsUnitSource s') (hA : A s = 0)
    (hw : Vec7.cross s.u s.v = Vec7.zero) (hr : Vec7.sq s.u ≠ 0) : SameTriple s s' ↔
    (s'.a = 0 ∧ s'.b = 0 ∧ Vec7.sq s'.u = Vec7.sq s.u ∧
      s'.v = Vec7.scale (Vec7.dot s.u s.v / Vec7.sq s.u) s'.u) := by
  rw [critical_fiber s s' hs hs' hA, gram_fiber_collinear s.u s.v s'.u s'.v hr hw]

/-- Remaining collinear endpoint. -/
theorem critical_collinear_endpoint (s s' : State)
    (hs : IsUnitSource s) (hs' : IsUnitSource s') (hA : A s = 0)
    (hu : s.u = Vec7.zero) : SameTriple s s' ↔
    (s'.a = 0 ∧ s'.b = 0 ∧ s'.u = Vec7.zero ∧ Vec7.sq s'.v = Vec7.sq s.v) := by
  rw [critical_fiber s s' hs hs' hA, hu, gram_fiber_first_zero]

end
end SedenionicHopf
