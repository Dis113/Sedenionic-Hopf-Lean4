import SedenionicHopf.Completion

/-! Real unit-source part of Theorem 6.9. The witness below is its explicit
quadratic evaluation, not a separately verified complex matrix representation.
The positive eigenvalue bounds and the complex mixed-state face need a further
spectral/positive-matrix formalization. -/
namespace SedenionicHopf
namespace Witness
open Completion
noncomputable section
set_option maxHeartbeats 0

local infixl:65 " -ᵥ " => Vec7.sub

def blockDot (u v : Block) : ℝ := u.re*v.re + Vec7.dot u.im v.im + u.height*v.height

def pairEval (s v : State) : ℝ := 2*sourceSq v - blockDot (h0 s) (h0 v) - blockDot (h1 s) (h1 v)
def tripleEval (s v : State) : ℝ := 3*sourceSq v - blockDot (h0 s) (h0 v) - blockDot (h1 s) (h1 v) - blockDot (h2 s) (h2 v)

theorem block_diff_identity (u v : Block) : blockDiffSq u v = blockSq u + blockSq v - 2*blockDot u v := by
  simp only [blockDiffSq,scalars,two,blockSq,blockDot,Vec7.dot,Vec7.sq,Vec7.sub] <;> ring

theorem block_diff_zero_iff (u v : Block) : blockDiffSq u v = 0 ↔ u = v := by
  constructor
  · intro h
    unfold blockDiffSq at h
    have hs : Vec7.sq (scalars u -ᵥ scalars v) = 0 := by
      linarith [Vec7.sq_nonneg (scalars u -ᵥ scalars v),Vec7.sq_nonneg (u.im -ᵥ v.im)]
    have hi : Vec7.sq (u.im -ᵥ v.im) = 0 := by
      linarith [Vec7.sq_nonneg (scalars u -ᵥ scalars v),Vec7.sq_nonneg (u.im -ᵥ v.im)]
    have he := Vec7.sub_eq_zero (Vec7.sq_eq_zero hs)
    exact Block.ext (congrArg Vec7.x1 he) (Vec7.sub_eq_zero (Vec7.sq_eq_zero hi)) (congrArg Vec7.x2 he)
  · rintro rfl
    simp [blockDiffSq,Vec7.sq,Vec7.sub]

/-- Exact, finite-distance identity for two blocks. -/
theorem pair_secant (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    pairSq s v = 2*pairEval s v := by
  obtain ⟨h0s,h1s,_⟩ := hopf_unit s hs
  obtain ⟨h0v,h1v,_⟩ := hopf_unit v hv
  change sourceSq v = 1 at hv
  unfold pairSq pairEval
  rw [block_diff_identity,block_diff_identity,h0s,h1s,h0v,h1v,hv]
  ring

/-- Exact, finite-distance identity (6.13) for all three blocks. -/
theorem triple_secant (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    tripleSq s v = 2*tripleEval s v := by
  obtain ⟨h0s,h1s,h2s⟩ := hopf_unit s hs
  obtain ⟨h0v,h1v,h2v⟩ := hopf_unit v hv
  change sourceSq v = 1 at hv
  unfold tripleSq pairSq tripleEval
  rw [block_diff_identity,block_diff_identity,block_diff_identity,h0s,h1s,h2s,h0v,h1v,h2v,hv]
  ring

theorem pair_eval_nonnegative (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) : 0 ≤ pairEval s v := by
  linarith only [pair_secant s v hs hv,pairSq_nonneg s v]

theorem triple_eval_nonnegative (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) : 0 ≤ tripleEval s v := by
  linarith only [triple_secant s v hs hv,tripleSq_nonneg s v]

/-- The real zero set is exactly the joint fiber. -/
theorem pair_zero_iff (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    pairEval s v = 0 ↔ SameTriple s v := by
  constructor
  · intro h
    have hh := pair_secant s v hs hv
    unfold pairSq at hh
    have h0' : blockDiffSq (h0 s) (h0 v) = 0 := by
      linarith [blockDiffSq_nonneg (h0 s) (h0 v),blockDiffSq_nonneg (h1 s) (h1 v)]
    have h1' : blockDiffSq (h1 s) (h1 v) = 0 := by
      linarith [blockDiffSq_nonneg (h0 s) (h0 v),blockDiffSq_nonneg (h1 s) (h1 v)]
    exact (pair01_complete s v).mp ⟨(block_diff_zero_iff _ _).mp h0',(block_diff_zero_iff _ _).mp h1'⟩
  · intro h
    have h0' := (block_diff_zero_iff _ _).mpr h.1
    have h1' := (block_diff_zero_iff _ _).mpr h.2.1
    have hh := pair_secant s v hs hv
    unfold pairSq at hh
    linarith

theorem triple_zero_iff (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    tripleEval s v = 0 ↔ SameTriple s v := by
  constructor
  · intro h
    have hh := triple_secant s v hs hv
    unfold tripleSq at hh
    have hp : pairSq s v = 0 := by linarith [pairSq_nonneg s v,blockDiffSq_nonneg (h2 s) (h2 v)]
    exact (pair_zero_iff s v hs hv).mp (by linarith only [hp,pair_secant s v hs hv])
  · intro h
    have hp := (pair_zero_iff s v hs hv).mpr h
    have h2' := (block_diff_zero_iff _ _).mpr h.2.2
    have hh := triple_secant s v hs hv
    unfold tripleSq at hh
    linarith only [hp,h2',hh,pair_secant s v hs hv]

theorem regular_zero_set (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) (ha : 0 < A s) :
    tripleEval s v = 0 ↔ s = v ∨ s = negState v :=
  (triple_zero_iff s v hs hv).trans (regular_fiber s v ha)

end
end Witness
end SedenionicHopf
