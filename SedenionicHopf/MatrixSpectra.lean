import SedenionicHopf.MatrixWitness
import SedenionicHopf.SpectralBlocks

/-! Revision 3: full 16×16 characteristic determinants on the critical slice
z=k e₃, with arbitrary d and ξ, including k=0. Also the general critical
matrix reduction, without a choice of axis. Proof-source draft. -/
namespace SedenionicHopf
namespace MatrixSpectra
noncomputable section
open Matrix MatrixWitness
open scoped Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cdet {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (x : ℝ) : ℝ :=
  Matrix.det (x • (1 : Matrix ι ι ℝ) - M)

theorem cdet_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (e : κ ≃ ι) (x : ℝ) : cdet (M.submatrix e e) x = cdet M x := by
  have h : (x • (1 : Matrix κ κ ℝ) - M.submatrix e e) =
      (x • (1 : Matrix ι ι ℝ) - M).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.submatrix_apply, Matrix.one_apply]
    · have he : e i ≠ e j := fun h => hij (e.injective h)
      simp [Matrix.submatrix_apply, Matrix.one_apply,hij,he]
  unfold cdet
  rw [h, Matrix.det_submatrix_equiv_self]

theorem cdet_fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (x : ℝ) :
    cdet (Matrix.fromBlocks M 0 0 N) x = cdet M x * cdet N x := by
  have h : x • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - Matrix.fromBlocks M 0 0 N =
      Matrix.fromBlocks (x • (1 : Matrix ι ι ℝ) - M) 0 0 (x • (1 : Matrix κ κ ℝ) - N) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply]
  unfold cdet
  rw [h, Matrix.det_fromBlocks_zero₂₁]

theorem cdet_blockDiagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : κ → Matrix ι ι ℝ) (x : ℝ) :
    cdet (Matrix.blockDiagonal M) x = ∏ j, cdet (M j) x := by
  have h : x • (1 : Matrix (ι × κ) (ι × κ) ℝ) - Matrix.blockDiagonal M =
      Matrix.blockDiagonal (fun j => x • (1 : Matrix ι ι ℝ) - M j) := by
    ext i j
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    by_cases h : k = l <;> simp [Matrix.blockDiagonal_apply, Matrix.one_apply, h]
  unfold cdet
  rw [h, Matrix.det_blockDiagonal]

private theorem rho_cube : rho^3 = 3*rho := by linear_combination rho*rho_sq
private theorem rho_four : rho^4 = 9 := by linear_combination (rho^2+3)*rho_sq

/-- Critical data in Fourier coordinates: the scalar/mixed terms vanish. -/
def criticalK0 (d0 xi0 : ℝ) (w : Vec7) : Mat16 := gamma ⟨xi0,w,d0⟩
def criticalKr (r d0 xi0 : ℝ) (w : Vec7) : Mat16 :=
  (rotMat r)ᵀ * gamma ⟨-xi0/2+r*d0/2,w,-d0/2-r*xi0/2⟩ * rotMat r

def criticalHalf (d0 xi0 : ℝ) (w : Vec7) : Mat16 :=
  (1/2 : ℝ) • (criticalK0 d0 xi0 w + criticalKr rho d0 xi0 w)
def criticalThird (d0 xi0 : ℝ) (w : Vec7) : Mat16 :=
  (1/3 : ℝ) • (criticalK0 d0 xi0 w + criticalKr rho d0 xi0 w + criticalKr (-rho) d0 xi0 w)

/-- Full, orientation-independent critical half-sum of the first two blocks. -/
def criticalPairClosed (d0 xi0 : ℝ) (w : Vec7) : Mat16 :=
  !![(((1/4) * d0) + ((-1) * (1/4) * rho * xi0)), (((1/4) * d0 * rho) + ((1/4) * xi0)), ((1/4) * rho * w.x1), ((1/4) * rho * w.x2), ((1/4) * rho * w.x3), ((1/4) * rho * w.x4), ((1/4) * rho * w.x5), ((1/4) * rho * w.x6), ((1/4) * rho * w.x7), ((-1) * (1/4) * w.x1), ((-1) * (1/4) * w.x2), ((-1) * (1/4) * w.x3), ((-1) * (1/4) * w.x4), ((-1) * (1/4) * w.x5), ((-1) * (1/4) * w.x6), ((-1) * (1/4) * w.x7);
    (((1/4) * d0 * rho) + ((1/4) * xi0)), (((-1) * (1/4) * d0) + ((1/4) * rho * xi0)), ((1/4) * w.x1), ((1/4) * w.x2), ((1/4) * w.x3), ((1/4) * w.x4), ((1/4) * w.x5), ((1/4) * w.x6), ((1/4) * w.x7), ((1/4) * rho * w.x1), ((1/4) * rho * w.x2), ((1/4) * rho * w.x3), ((1/4) * rho * w.x4), ((1/4) * rho * w.x5), ((1/4) * rho * w.x6), ((1/4) * rho * w.x7);
    ((1/4) * rho * w.x1), ((1/4) * w.x1), d0, 0, 0, 0, 0, 0, 0, xi0, ((-1) * w.x3), w.x2, ((-1) * w.x5), w.x4, w.x7, ((-1) * w.x6);
    ((1/4) * rho * w.x2), ((1/4) * w.x2), 0, d0, 0, 0, 0, 0, 0, w.x3, xi0, ((-1) * w.x1), ((-1) * w.x6), ((-1) * w.x7), w.x4, w.x5;
    ((1/4) * rho * w.x3), ((1/4) * w.x3), 0, 0, d0, 0, 0, 0, 0, ((-1) * w.x2), w.x1, xi0, ((-1) * w.x7), w.x6, ((-1) * w.x5), w.x4;
    ((1/4) * rho * w.x4), ((1/4) * w.x4), 0, 0, 0, d0, 0, 0, 0, w.x5, w.x6, w.x7, xi0, ((-1) * w.x1), ((-1) * w.x2), ((-1) * w.x3);
    ((1/4) * rho * w.x5), ((1/4) * w.x5), 0, 0, 0, 0, d0, 0, 0, ((-1) * w.x4), w.x7, ((-1) * w.x6), w.x1, xi0, w.x3, ((-1) * w.x2);
    ((1/4) * rho * w.x6), ((1/4) * w.x6), 0, 0, 0, 0, 0, d0, 0, ((-1) * w.x7), ((-1) * w.x4), w.x5, w.x2, ((-1) * w.x3), xi0, w.x1;
    ((1/4) * rho * w.x7), ((1/4) * w.x7), 0, 0, 0, 0, 0, 0, d0, w.x6, ((-1) * w.x5), ((-1) * w.x4), w.x3, w.x2, ((-1) * w.x1), xi0;
    ((-1) * (1/4) * w.x1), ((1/4) * rho * w.x1), xi0, w.x3, ((-1) * w.x2), w.x5, ((-1) * w.x4), ((-1) * w.x7), w.x6, ((-1) * d0), 0, 0, 0, 0, 0, 0;
    ((-1) * (1/4) * w.x2), ((1/4) * rho * w.x2), ((-1) * w.x3), xi0, w.x1, w.x6, w.x7, ((-1) * w.x4), ((-1) * w.x5), 0, ((-1) * d0), 0, 0, 0, 0, 0;
    ((-1) * (1/4) * w.x3), ((1/4) * rho * w.x3), w.x2, ((-1) * w.x1), xi0, w.x7, ((-1) * w.x6), w.x5, ((-1) * w.x4), 0, 0, ((-1) * d0), 0, 0, 0, 0;
    ((-1) * (1/4) * w.x4), ((1/4) * rho * w.x4), ((-1) * w.x5), ((-1) * w.x6), ((-1) * w.x7), xi0, w.x1, w.x2, w.x3, 0, 0, 0, ((-1) * d0), 0, 0, 0;
    ((-1) * (1/4) * w.x5), ((1/4) * rho * w.x5), w.x4, ((-1) * w.x7), w.x6, ((-1) * w.x1), xi0, ((-1) * w.x3), w.x2, 0, 0, 0, 0, ((-1) * d0), 0, 0;
    ((-1) * (1/4) * w.x6), ((1/4) * rho * w.x6), w.x7, w.x4, ((-1) * w.x5), ((-1) * w.x2), w.x3, xi0, ((-1) * w.x1), 0, 0, 0, 0, 0, ((-1) * d0), 0;
    ((-1) * (1/4) * w.x7), ((1/4) * rho * w.x7), ((-1) * w.x6), w.x5, w.x4, ((-1) * w.x3), ((-1) * w.x2), w.x1, xi0, 0, 0, 0, 0, 0, 0, ((-1) * d0)]

/-- Full critical triple, equation (7.7) after dividing the witness by three.
    The first two coordinates vanish and the imaginary block is M. -/
def criticalTripleClosed (d0 xi0 : ℝ) (w : Vec7) : Mat16 :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, d0, 0, 0, 0, 0, 0, 0, xi0, ((-1) * w.x3), w.x2, ((-1) * w.x5), w.x4, w.x7, ((-1) * w.x6);
    0, 0, 0, d0, 0, 0, 0, 0, 0, w.x3, xi0, ((-1) * w.x1), ((-1) * w.x6), ((-1) * w.x7), w.x4, w.x5;
    0, 0, 0, 0, d0, 0, 0, 0, 0, ((-1) * w.x2), w.x1, xi0, ((-1) * w.x7), w.x6, ((-1) * w.x5), w.x4;
    0, 0, 0, 0, 0, d0, 0, 0, 0, w.x5, w.x6, w.x7, xi0, ((-1) * w.x1), ((-1) * w.x2), ((-1) * w.x3);
    0, 0, 0, 0, 0, 0, d0, 0, 0, ((-1) * w.x4), w.x7, ((-1) * w.x6), w.x1, xi0, w.x3, ((-1) * w.x2);
    0, 0, 0, 0, 0, 0, 0, d0, 0, ((-1) * w.x7), ((-1) * w.x4), w.x5, w.x2, ((-1) * w.x3), xi0, w.x1;
    0, 0, 0, 0, 0, 0, 0, 0, d0, w.x6, ((-1) * w.x5), ((-1) * w.x4), w.x3, w.x2, ((-1) * w.x1), xi0;
    0, 0, xi0, w.x3, ((-1) * w.x2), w.x5, ((-1) * w.x4), ((-1) * w.x7), w.x6, ((-1) * d0), 0, 0, 0, 0, 0, 0;
    0, 0, ((-1) * w.x3), xi0, w.x1, w.x6, w.x7, ((-1) * w.x4), ((-1) * w.x5), 0, ((-1) * d0), 0, 0, 0, 0, 0;
    0, 0, w.x2, ((-1) * w.x1), xi0, w.x7, ((-1) * w.x6), w.x5, ((-1) * w.x4), 0, 0, ((-1) * d0), 0, 0, 0, 0;
    0, 0, ((-1) * w.x5), ((-1) * w.x6), ((-1) * w.x7), xi0, w.x1, w.x2, w.x3, 0, 0, 0, ((-1) * d0), 0, 0, 0;
    0, 0, w.x4, ((-1) * w.x7), w.x6, ((-1) * w.x1), xi0, ((-1) * w.x3), w.x2, 0, 0, 0, 0, ((-1) * d0), 0, 0;
    0, 0, w.x7, w.x4, ((-1) * w.x5), ((-1) * w.x2), w.x3, xi0, ((-1) * w.x1), 0, 0, 0, 0, 0, ((-1) * d0), 0;
    0, 0, ((-1) * w.x6), w.x5, w.x4, ((-1) * w.x3), ((-1) * w.x2), w.x1, xi0, 0, 0, 0, 0, 0, 0, ((-1) * d0)]

theorem criticalHalf_closed (d0 xi0 : ℝ) (w : Vec7) :
    criticalHalf d0 xi0 w = criticalPairClosed d0 xi0 w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [criticalHalf,criticalK0,criticalKr,criticalPairClosed, gamma,rotMat,
      Matrix.mul_apply, Matrix.transpose_apply,Matrix.smul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [rho_sq,rho_cube,rho_four] <;> ring

theorem criticalThird_closed (d0 xi0 : ℝ) (w : Vec7) :
    criticalThird d0 xi0 w = criticalTripleClosed d0 xi0 w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [criticalThird,criticalK0,criticalKr,criticalTripleClosed,gamma,rotMat,
      Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [rho_sq,rho_cube,rho_four] <;> ring

theorem critical_K0_of_state (s : State) (h : A s = 0) :
    K0 s = criticalK0 (d s) (xi s) (z s) := by
  obtain ⟨ha,hb⟩ := scalar_zero s h
  have hh : h0 s = ⟨xi s,z s,d s⟩ := by
    apply Block.ext <;> simp [h0,block0,fourier,c,t,p,q,ha,hb,Vec7.add,Vec7.sub,Vec7.scale] <;>
      try (apply Vec7.ext <;> simp)
  rw [K0,hh,criticalK0]

theorem critical_blockRot (s : State) (h : A s = 0) (r : ℝ) :
    blockRot r (fourier s) = ⟨-xi s/2+r*d s/2,z s,-d s/2-r*xi s/2⟩ := by
  obtain ⟨ha,hb⟩ := scalar_zero s h
  apply Block.ext <;> simp [blockRot,fourier,c,t,p,q,ha,hb,Vec7.add,Vec7.sub,Vec7.scale] <;>
    try ring <;> try (apply Vec7.ext <;> simp)

theorem critical_H2_of_state (s : State) (h : A s = 0) :
    halfPair s = criticalPairClosed (d s) (xi s) (z s) := by
  rw [← criticalHalf_closed,halfPair,critical_K0_of_state s h,K1,h1,critical_blockRot s h] <;> rfl

theorem critical_H3_of_state (s : State) (h : A s = 0) :
    thirdTriple s = criticalTripleClosed (d s) (xi s) (z s) := by
  rw [← criticalThird_closed,thirdTriple,critical_K0_of_state s h,K1,K2,h1,h2,
    critical_blockRot s h,critical_blockRot s h] <;> rfl

/-- Axis slice; ζ may be signed. The collinear endpoint is included. -/
def axis (k : ℝ) : Vec7 := ⟨0,0,k,0,0,0,0⟩

def criticalAxisPair (d0 xi0 k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(((1/4) * d0) + ((-1) * (1/4) * rho * xi0)), (((1/4) * d0 * rho) + ((1/4) * xi0)), ((1/4) * k * rho), ((-1) * (1/4) * k);
    (((1/4) * d0 * rho) + ((1/4) * xi0)), (((-1) * (1/4) * d0) + ((1/4) * rho * xi0)), ((1/4) * k), ((1/4) * k * rho);
    ((1/4) * k * rho), ((1/4) * k), d0, xi0;
    ((-1) * (1/4) * k), ((1/4) * k * rho), xi0, ((-1) * d0)]

def criticalAxisTriple (d0 xi0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
    0, 0, 0, 0;
    0, 0, d0, xi0;
    0, 0, xi0, ((-1) * d0)]

def transverse (d0 xi0 k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d0, 0, xi0, ((-1) * k);
    0, d0, k, xi0;
    xi0, k, ((-1) * d0), 0;
    ((-1) * k), xi0, 0, ((-1) * d0)]

def pairQuartic (d0 xi0 x : ℝ) : ℝ := ((x ^ 4) + ((-1) * (1/4) * (x ^ 2) * ((3 * (d0 ^ 2)) + (3 * (xi0 ^ 2)) + 2)) + ((1/16) * (((3 * (d0 ^ 2)) + (3 * (xi0 ^ 2)) + (-1)) ^ 2)))

theorem criticalAxisPair_det (d0 xi0 k x : ℝ) (h : k^2+d0^2+xi0^2=1) :
    cdet (criticalAxisPair d0 xi0 k) x = pairQuartic d0 xi0 x := by
  unfold cdet
  rw [SpectralBlocks.det_four]
  simp [criticalAxisPair,pairQuartic,Matrix.one_apply,Matrix.smul_apply]
  linear_combination (((1/16) * (d0 ^ 4)) + ((-1) * (3/32) * (d0 ^ 2) * (k ^ 2)) + ((-1) * (1/16) * (d0 ^ 2) * (x ^ 2)) + ((1/8) * (d0 ^ 2) * (xi0 ^ 2)) + ((1/256) * (k ^ 4) * (rho ^ 2)) + ((5/256) * (k ^ 4)) + ((-1) * (1/8) * (k ^ 2) * (x ^ 2)) + ((-1) * (3/32) * (k ^ 2) * (xi0 ^ 2)) + ((-1) * (1/16) * (x ^ 2) * (xi0 ^ 2)) + ((1/16) * (xi0 ^ 4))) * rho_sq + (((-1) * (5/16) * (d0 ^ 2)) + ((1/16) * (k ^ 2)) + ((-1) * (1/2) * (x ^ 2)) + ((-1) * (5/16) * (xi0 ^ 2)) + (1/16)) * h

theorem criticalAxisTriple_det (d0 xi0 x : ℝ) :
    cdet (criticalAxisTriple d0 xi0) x = x^2*(x^2-d0^2-xi0^2) := by
  unfold cdet
  rw [SpectralBlocks.det_four]
  simp [criticalAxisTriple,Matrix.one_apply,Matrix.smul_apply] <;> ring

theorem transverse_det (d0 xi0 k x : ℝ) (h : k^2+d0^2+xi0^2=1) :
    cdet (transverse d0 xi0 k) x = (x^2-1)^2 := by
  unfold cdet
  rw [SpectralBlocks.det_four]
  simp [transverse,Matrix.one_apply,Matrix.smul_apply]
  linear_combination ((d0 ^ 2) + (k ^ 2) + ((-1) * 2 * (x ^ 2)) + (xi0 ^ 2) + 1) * h

/-- Explicit permutation of the 16 coordinates into four 4×4 blocks. -/
def criticalEquiv : (Fin 4 × Fin 4) ≃ Fin 16 where
  toFun ij := ((![![0, 1, 4, 11], ![2, 3, 9, 10], ![5, 8, 12, 15], ![6, 7, 13, 14]] : Fin 4 → Fin 4 → Fin 16) ij.2) ij.1
  invFun := (![(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (0, 3), (1, 3), (1, 2), (2, 1), (3, 1), (3, 0), (2, 2), (2, 3), (3, 3), (3, 2)] : Fin 16 → Fin 4 × Fin 4)
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
  right_inv := by intro i; fin_cases i <;> decide

def criticalBlocksPair (d0 xi0 k : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun j => if j = 0 then criticalAxisPair d0 xi0 k else
    transverse d0 xi0 (if j = 3 then -k else k)
def criticalBlocksTriple (d0 xi0 k : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun j => if j = 0 then criticalAxisTriple d0 xi0 else
    transverse d0 xi0 (if j = 3 then -k else k)

theorem critical_pair_reduce (d0 xi0 k : ℝ) :
    (criticalPairClosed d0 xi0 (axis k)).submatrix criticalEquiv criticalEquiv =
      Matrix.blockDiagonal (criticalBlocksPair d0 xi0 k) := by
  ext i j
  obtain ⟨i,k₁⟩ := i
  obtain ⟨j,k₂⟩ := j
  fin_cases i <;> fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [Matrix.submatrix_apply,criticalEquiv,Matrix.blockDiagonal_apply,
      criticalPairClosed,criticalBlocksPair,criticalAxisPair,transverse,axis] <;> ring

theorem critical_triple_reduce (d0 xi0 k : ℝ) :
    (criticalTripleClosed d0 xi0 (axis k)).submatrix criticalEquiv criticalEquiv =
      Matrix.blockDiagonal (criticalBlocksTriple d0 xi0 k) := by
  ext i j
  obtain ⟨i,k₁⟩ := i
  obtain ⟨j,k₂⟩ := j
  fin_cases i <;> fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [Matrix.submatrix_apply,criticalEquiv,Matrix.blockDiagonal_apply,
      criticalTripleClosed,criticalBlocksTriple,criticalAxisTriple,transverse,axis] <;> ring

/-- All 16 characteristic factors of the critical half-pair on the axis slice.
    The factor (x²-1)^6 is not an assumed multiplicity. -/
theorem critical_pair_full_det (d0 xi0 k x : ℝ) (h : k^2+d0^2+xi0^2=1) :
    cdet (criticalPairClosed d0 xi0 (axis k)) x =
      (x^2-1)^6 * pairQuartic d0 xi0 x := by
  rw [← cdet_submatrix _ criticalEquiv,critical_pair_reduce,cdet_blockDiagonal]
  have hn : (-k)^2+d0^2+xi0^2=1 := by nlinarith only [h]
  simp [Fin.prod_univ_succ,criticalBlocksPair,criticalAxisPair_det _ _ _ _ h,
    transverse_det _ _ _ _ h,transverse_det _ _ _ _ hn] <;> ring

theorem critical_triple_full_det (d0 xi0 k x : ℝ) (h : k^2+d0^2+xi0^2=1) :
    cdet (criticalTripleClosed d0 xi0 (axis k)) x =
      (x^2-1)^6 * x^2*(x^2-d0^2-xi0^2) := by
  rw [← cdet_submatrix _ criticalEquiv,critical_triple_reduce,cdet_blockDiagonal]
  have hn : (-k)^2+d0^2+xi0^2=1 := by nlinarith only [h]
  simp [Fin.prod_univ_succ,criticalBlocksTriple,criticalAxisTriple_det,
    transverse_det _ _ _ _ h,transverse_det _ _ _ _ hn] <;> ring

/-- Actual source version. Here hnorm is the critical Fourier norm relation;
    it is also derived in CriticalGap. -/
theorem actual_pair_axis_det (s : State) (k x : ℝ) (ha : A s = 0)
    (hz : z s = axis k) (hnorm : k^2+(d s)^2+(xi s)^2=1) :
    cdet (halfPair s) x = (x^2-1)^6 * pairQuartic (d s) (xi s) x := by
  rw [critical_H2_of_state s ha,hz,critical_pair_full_det _ _ _ _ hnorm]

theorem actual_triple_axis_det (s : State) (k x : ℝ) (ha : A s = 0)
    (hz : z s = axis k) (hnorm : k^2+(d s)^2+(xi s)^2=1) :
    cdet (thirdTriple s) x = (x^2-1)^6 * x^2*(x^2-(d s)^2-(xi s)^2) := by
  rw [critical_H3_of_state s ha,hz,critical_triple_full_det _ _ _ _ hnorm]

end
end MatrixSpectra
end SedenionicHopf
