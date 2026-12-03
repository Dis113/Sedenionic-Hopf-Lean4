import SedenionicHopf.MatrixWitness
import SedenionicHopf.Witness

/-! The real secant identity with the actual matrix witness, rather than a
separately defined scalar expression. -/
namespace SedenionicHopf
namespace MatrixBridge
noncomputable section
open Matrix MatrixWitness Witness Completion
open scoped Matrix BigOperators
set_option maxHeartbeats 0

def eval (M : Mat16) (v : State) : ℝ :=
  dotProduct (coordinates v) (M *ᵥ coordinates v)

theorem eval_add (M N : Mat16) (v : State) : eval (M+N) v = eval M v+eval N v := by
  simp only [eval,Matrix.add_mulVec,dotProduct_add]

theorem eval_sub (M N : Mat16) (v : State) : eval (M-N) v = eval M v-eval N v := by
  simp only [eval,Matrix.sub_mulVec,dotProduct_sub]

theorem eval_one (v : State) : eval (1 : Mat16) v = sourceSq v := by
  simpa only [eval,Matrix.one_mulVec] using coordinates_sq v

theorem eval_gamma (n : Block) (v : State) : eval (gamma n) v = blockDot n (h0 v) :=
  gamma_eval n v

theorem eval_conjugate (r : ℝ) (n : Block) (v : State) :
    eval ((rotMat r)ᵀ * gamma n * rotMat r) v = eval (gamma n) (rotate r v) := by
  unfold eval
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,rot_coordinates] <;> rfl

theorem eval_K0 (s v : State) : eval (K0 s) v = blockDot (h0 s) (h0 v) :=
  eval_gamma _ _

theorem eval_K1 (s v : State) : eval (K1 s) v = blockDot (h1 s) (h1 v) := by
  rw [K1,eval_conjugate,eval_gamma,h0_rotate rho rho_sq] <;> rfl

theorem eval_K2 (s v : State) : eval (K2 s) v = blockDot (h2 s) (h2 v) := by
  rw [K2,eval_conjugate,eval_gamma,h0_rotate (-rho) (by nlinarith only [rho_sq])] <;> rfl

theorem eval_W2 (s v : State) : eval (W2 s) v = pairEval s v := by
  rw [W2,eval_add,eval_sub,eval_sub,eval_one,eval_K0,eval_K1]
  unfold pairEval
  ring

theorem eval_W3 (s v : State) : eval (W3 s) v = tripleEval s v := by
  rw [W3,eval_add,eval_W2,eval_sub,eval_one,eval_K2]
  unfold tripleEval pairEval
  ring

/-- The actual matrix version of the pair secant identity, for unit sources. -/
theorem pair_matrix_secant (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    pairSq s v = 2*eval (W2 s) v := by
  rw [eval_W2]
  exact pair_secant s v hs hv

theorem triple_matrix_secant (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    tripleSq s v = 2*eval (W3 s) v := by
  rw [eval_W3]
  exact triple_secant s v hs hv

theorem matrix_zero_iff (s v : State) (hs : IsUnitSource s) (hv : IsUnitSource v) :
    eval (W3 s) v = 0 ↔ SameTriple s v := by
  rw [eval_W3]
  exact triple_zero_iff s v hs hv

end
end MatrixBridge
end SedenionicHopf
