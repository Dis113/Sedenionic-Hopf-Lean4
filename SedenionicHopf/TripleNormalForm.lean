import SedenionicHopf.MatrixSpectra

/-! Revision 3: complete 16×16 normalized triple characteristic determinant
on the canonical source family (a+b e₁,c e₂), not just its reduced cubic.
The reduction of every real source to this form by metric-preserving rotations
and G₂ is still outstanding in Lean. -/
namespace SedenionicHopf
namespace TripleNormalForm
noncomputable section
open Matrix MatrixWitness MatrixSpectra
open scoped Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def canonicalSource (a b c : ℝ) : State := ⟨a,0,⟨b,0,0,0,0,0,0⟩,⟨0,c,0,0,0,0,0⟩⟩

def normalizedW (s : State) : Mat16 := (1/3 : ℝ) • W3 s

def regularClosed (a b c : ℝ) : Mat16 :=
  !![(1 + ((-1) * (a ^ 2))), 0, ((-1) * a * b), 0, 0, 0, 0, 0, 0, 0, ((-1) * a * c), 0, 0, 0, 0, 0;
    0, ((a ^ 2) + 1), 0, (a * c), 0, 0, 0, 0, 0, ((-1) * a * b), 0, 0, 0, 0, 0, 0;
    ((-1) * a * b), 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, 0, 0, ((-1) * 2 * b * c), 0, 0, 0, 0, 0;
    0, (a * c), 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, (2 * b * c), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((-1) * 2 * b * c);
    0, 0, 0, 0, 0, 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, 0, 0, (2 * b * c), 0;
    0, 0, 0, 0, 0, 0, 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, 0, 0, ((-1) * 2 * b * c), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (((-1) * (b ^ 2)) + (c ^ 2) + 1), 0, 0, 0, (2 * b * c), 0, 0, 0;
    0, ((-1) * a * b), 0, (2 * b * c), 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0, 0, 0, 0, 0, 0;
    ((-1) * a * c), 0, ((-1) * 2 * b * c), 0, 0, 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (2 * b * c), 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, ((-1) * 2 * b * c), 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0, 0;
    0, 0, 0, 0, 0, 0, (2 * b * c), 0, 0, 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1), 0;
    0, 0, 0, 0, 0, ((-1) * 2 * b * c), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1)]

private theorem rho_cube : rho^3 = 3*rho := by linear_combination rho*rho_sq
private theorem rho_four : rho^4 = 9 := by linear_combination (rho^2+3)*rho_sq

theorem canonical_closed (a b c : ℝ) : normalizedW (canonicalSource a b c) = regularClosed a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedW,W3,W2,K0,K1,K2,canonicalSource,regularClosed,gamma,rotMat,
      h0,h1,h2,block0,blockRot,fourier,SedenionicHopf.c,t,d,xi,z,p,q,
      Vec7.cross,Vec7.dot,Vec7.sq,Vec7.scale,Vec7.add,Vec7.sub,
      Matrix.one_apply,Matrix.transpose_apply,Matrix.mul_apply,Matrix.smul_apply,
      Fin.sum_univ_succ] <;> ring_nf <;> simp only [rho_sq,rho_cube,rho_four] <;> ring

def firstBlock (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 + ((-1) * (a ^ 2))), ((-1) * a * b), ((-1) * a * c);
    ((-1) * a * b), (((-1) * (b ^ 2)) + (c ^ 2) + 1), ((-1) * 2 * b * c);
    ((-1) * a * c), ((-1) * 2 * b * c), ((b ^ 2) + ((-1) * (c ^ 2)) + 1)]

def secondBlock (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![((a ^ 2) + 1), (a * c), ((-1) * a * b);
    (a * c), (((-1) * (b ^ 2)) + (c ^ 2) + 1), (2 * b * c);
    ((-1) * a * b), (2 * b * c), ((b ^ 2) + ((-1) * (c ^ 2)) + 1)]

def axialBlock (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(((-1) * (b ^ 2)) + (c ^ 2) + 1), 0;
    0, ((b ^ 2) + ((-1) * (c ^ 2)) + 1)]

def transverseBlock (b c sign : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1-b^2+c^2,sign*2*b*c;sign*2*b*c,1+b^2-c^2]

def regularTransverse (b c : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun j => transverseBlock b c (if j=0 ∨ j=2 then -1 else 1)

abbrev RegIndex := Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 × Fin 4)))

def regEquiv : RegIndex ≃ Fin 16 where
  toFun := Sum.elim (![0, 2, 10] : Fin 3 → Fin 16)
    (Sum.elim (![1, 3, 9] : Fin 3 → Fin 16)
      (Sum.elim (![4, 11] : Fin 2 → Fin 16)
        (fun ij => ((![![5, 15], ![6, 14], ![7, 13], ![8, 12]] : Fin 4 → Fin 2 → Fin 16) ij.2) ij.1)))
  invFun := (![Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inl 1, Sum.inr (Sum.inl 1), Sum.inr (Sum.inr (Sum.inl 0)), Sum.inr (Sum.inr (Sum.inr (0, 0))), Sum.inr (Sum.inr (Sum.inr (0, 1))), Sum.inr (Sum.inr (Sum.inr (0, 2))), Sum.inr (Sum.inr (Sum.inr (0, 3))), Sum.inr (Sum.inl 2), Sum.inl 2, Sum.inr (Sum.inr (Sum.inl 1)), Sum.inr (Sum.inr (Sum.inr (1, 3))), Sum.inr (Sum.inr (Sum.inr (1, 2))), Sum.inr (Sum.inr (Sum.inr (1, 1))), Sum.inr (Sum.inr (Sum.inr (1, 0)))] : Fin 16 → RegIndex)
  left_inv := by
    rintro (i | i | i | ⟨i,j⟩)
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> decide
  right_inv := by intro i; fin_cases i <;> decide

def reducedRegular (a b c : ℝ) : Matrix RegIndex RegIndex ℝ :=
  Matrix.fromBlocks (firstBlock a b c) 0 0
    (Matrix.fromBlocks (secondBlock a b c) 0 0
      (Matrix.fromBlocks (axialBlock b c) 0 0 (Matrix.blockDiagonal (regularTransverse b c))))

theorem canonical_reduction (a b c : ℝ) :
    (regularClosed a b c).submatrix regEquiv regEquiv = reducedRegular a b c := by
  ext i j
  rcases i with i|i|i|⟨i,ki⟩ <;> rcases j with j|j|j|⟨j,kj⟩ <;>
    fin_cases i <;> fin_cases j <;> (try fin_cases ki) <;> (try fin_cases kj) <;>
    simp [Matrix.submatrix_apply,regEquiv,reducedRegular,regularClosed,firstBlock,
      secondBlock,axialBlock,regularTransverse,transverseBlock,Matrix.blockDiagonal_apply] <;> ring

theorem firstBlock_det (a b c x : ℝ) (h : a^2+b^2+c^2=1) :
    cdet (firstBlock a b c) x = x*(x-1)*(x-2+a^2) := by
  unfold cdet
  rw [Matrix.det_fin_three]
  simp [firstBlock,Matrix.one_apply,Matrix.smul_apply]
  linear_combination (((-1) * (b ^ 2) * x) + (b ^ 2) + ((-1) * (c ^ 2) * x) + (c ^ 2) + ((-1) * x) + 1) * h

theorem secondBlock_det (a b c x : ℝ) (h : a^2+b^2+c^2=1) :
    cdet (secondBlock a b c) x = SpectralBlocks.cubic (a^2) (b^2-c^2) x := by
  unfold cdet
  rw [Matrix.det_fin_three]
  simp [secondBlock,SpectralBlocks.cubic,Matrix.one_apply,Matrix.smul_apply]
  linear_combination (((-1) * 2 * (a ^ 4)) + (2 * (a ^ 2) * (b ^ 2)) + (2 * (a ^ 2) * (c ^ 2)) + (2 * (a ^ 2)) + ((-1) * (b ^ 2) * x) + (b ^ 2) + ((-1) * (c ^ 2) * x) + (c ^ 2) + ((-1) * x) + 1) * h

theorem axialBlock_det (b c x : ℝ) : cdet (axialBlock b c) x = (x-1)^2-(b^2-c^2)^2 := by
  unfold cdet
  rw [Matrix.det_fin_two]
  simp [axialBlock,Matrix.one_apply,Matrix.smul_apply] <;> ring

theorem transverseBlock_det (a b c x sign : ℝ) (h : a^2+b^2+c^2=1) (hs : sign^2=1) :
    cdet (transverseBlock b c sign) x = (x-a^2)*(x-2+a^2) := by
  unfold cdet
  rw [Matrix.det_fin_two]
  simp [transverseBlock,Matrix.one_apply,Matrix.smul_apply]
  linear_combination ((a ^ 2) + ((-1) * (b ^ 2)) + ((-1) * (c ^ 2)) + (-1)) * h - 4*b^2*c^2*hs

/-- The full characteristic determinant (7.2) on the normal form. -/
theorem canonical_full_triple_det (a b c x : ℝ) (h : a^2+b^2+c^2=1) :
    cdet (normalizedW (canonicalSource a b c)) x =
      x*(x-1)*(x-a^2)^4*(x-2+a^2)^5*((x-1)^2-(b^2-c^2)^2)*
        SpectralBlocks.cubic (a^2) (b^2-c^2) x := by
  rw [canonical_closed,← cdet_submatrix _ regEquiv,canonical_reduction]
  unfold reducedRegular
  rw [cdet_fromBlocks,cdet_fromBlocks,cdet_fromBlocks,cdet_blockDiagonal,
    firstBlock_det _ _ _ _ h,secondBlock_det _ _ _ _ h,axialBlock_det]
  have ht : ∀ j : Fin 4, cdet (regularTransverse b c j) x = (x-a^2)*(x-2+a^2) := by
    intro j
    unfold regularTransverse
    split_ifs <;> apply transverseBlock_det a b c x _ h <;> norm_num
  simp [ht,Fintype.card_fin] <;> ring

end
end TripleNormalForm
end SedenionicHopf
