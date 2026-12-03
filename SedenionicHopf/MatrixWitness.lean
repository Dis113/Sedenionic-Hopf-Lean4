import SedenionicHopf.Core

/-! Revision 3: actual 16-dimensional real Clifford matrices of (6.1),
conjugated Brown blocks and real/complex positive witness. Coordinate order is
(a,b,u₁,…,u₇,v₁,…,v₇), a fixed permutation of the paper's order.
This is a proof-source draft; see CHECK_STATUS.txt. -/
namespace SedenionicHopf
namespace MatrixWitness
noncomputable section
open Matrix
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev Mat16 := Matrix (Fin 16) (Fin 16) ℝ

def coordinates (s : State) : Fin 16 → ℝ :=
  ![s.a,s.b,s.u.x1,s.u.x2,s.u.x3,s.u.x4,s.u.x5,s.u.x6,s.u.x7,
    s.v.x1,s.v.x2,s.v.x3,s.v.x4,s.v.x5,s.v.x6,s.v.x7]

/-- The actual matrix Γ(n), not merely its quadratic form. -/
def gamma (n : Block) : Mat16 :=
  !![n.height, n.re, 0, 0, 0, 0, 0, 0, 0, ((-1) * n.im.x1), ((-1) * n.im.x2), ((-1) * n.im.x3), ((-1) * n.im.x4), ((-1) * n.im.x5), ((-1) * n.im.x6), ((-1) * n.im.x7);
    n.re, ((-1) * n.height), n.im.x1, n.im.x2, n.im.x3, n.im.x4, n.im.x5, n.im.x6, n.im.x7, 0, 0, 0, 0, 0, 0, 0;
    0, n.im.x1, n.height, 0, 0, 0, 0, 0, 0, n.re, ((-1) * n.im.x3), n.im.x2, ((-1) * n.im.x5), n.im.x4, n.im.x7, ((-1) * n.im.x6);
    0, n.im.x2, 0, n.height, 0, 0, 0, 0, 0, n.im.x3, n.re, ((-1) * n.im.x1), ((-1) * n.im.x6), ((-1) * n.im.x7), n.im.x4, n.im.x5;
    0, n.im.x3, 0, 0, n.height, 0, 0, 0, 0, ((-1) * n.im.x2), n.im.x1, n.re, ((-1) * n.im.x7), n.im.x6, ((-1) * n.im.x5), n.im.x4;
    0, n.im.x4, 0, 0, 0, n.height, 0, 0, 0, n.im.x5, n.im.x6, n.im.x7, n.re, ((-1) * n.im.x1), ((-1) * n.im.x2), ((-1) * n.im.x3);
    0, n.im.x5, 0, 0, 0, 0, n.height, 0, 0, ((-1) * n.im.x4), n.im.x7, ((-1) * n.im.x6), n.im.x1, n.re, n.im.x3, ((-1) * n.im.x2);
    0, n.im.x6, 0, 0, 0, 0, 0, n.height, 0, ((-1) * n.im.x7), ((-1) * n.im.x4), n.im.x5, n.im.x2, ((-1) * n.im.x3), n.re, n.im.x1;
    0, n.im.x7, 0, 0, 0, 0, 0, 0, n.height, n.im.x6, ((-1) * n.im.x5), ((-1) * n.im.x4), n.im.x3, n.im.x2, ((-1) * n.im.x1), n.re;
    ((-1) * n.im.x1), 0, n.re, n.im.x3, ((-1) * n.im.x2), n.im.x5, ((-1) * n.im.x4), ((-1) * n.im.x7), n.im.x6, ((-1) * n.height), 0, 0, 0, 0, 0, 0;
    ((-1) * n.im.x2), 0, ((-1) * n.im.x3), n.re, n.im.x1, n.im.x6, n.im.x7, ((-1) * n.im.x4), ((-1) * n.im.x5), 0, ((-1) * n.height), 0, 0, 0, 0, 0;
    ((-1) * n.im.x3), 0, n.im.x2, ((-1) * n.im.x1), n.re, n.im.x7, ((-1) * n.im.x6), n.im.x5, ((-1) * n.im.x4), 0, 0, ((-1) * n.height), 0, 0, 0, 0;
    ((-1) * n.im.x4), 0, ((-1) * n.im.x5), ((-1) * n.im.x6), ((-1) * n.im.x7), n.re, n.im.x1, n.im.x2, n.im.x3, 0, 0, 0, ((-1) * n.height), 0, 0, 0;
    ((-1) * n.im.x5), 0, n.im.x4, ((-1) * n.im.x7), n.im.x6, ((-1) * n.im.x1), n.re, ((-1) * n.im.x3), n.im.x2, 0, 0, 0, 0, ((-1) * n.height), 0, 0;
    ((-1) * n.im.x6), 0, n.im.x7, n.im.x4, ((-1) * n.im.x5), ((-1) * n.im.x2), n.im.x3, n.re, ((-1) * n.im.x1), 0, 0, 0, 0, 0, ((-1) * n.height), 0;
    ((-1) * n.im.x7), 0, ((-1) * n.im.x6), n.im.x5, n.im.x4, ((-1) * n.im.x3), ((-1) * n.im.x2), n.im.x1, n.re, 0, 0, 0, 0, 0, 0, ((-1) * n.height)]

/-- Brown rotation on the imaginary pair, identity on the scalar pair. -/
def rotMat (r : ℝ) : Mat16 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0, 0, 0, 0, 0, 0;
    0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0, 0, 0, 0, 0;
    0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0, 0, 0, 0;
    0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r), 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0, ((1/2) * r);
    0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0, 0;
    0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0, 0;
    0, 0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0, 0;
    0, 0, 0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0, 0, 0;
    0, 0, 0, 0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0, 0;
    0, 0, 0, 0, 0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2), 0;
    0, 0, 0, 0, 0, 0, 0, 0, ((-1) * (1/2) * r), 0, 0, 0, 0, 0, 0, (-1/2)]

/-- The two conjugated matrices (6.4). -/
def K0 (s : State) : Mat16 := gamma (h0 s)
def K1 (s : State) : Mat16 := (rotMat rho)ᵀ * gamma (h1 s) * rotMat rho
def K2 (s : State) : Mat16 := (rotMat (-rho))ᵀ * gamma (h2 s) * rotMat (-rho)

def W2 (s : State) : Mat16 := (1-K0 s)+(1-K1 s)
def W3 (s : State) : Mat16 := W2 s+(1-K2 s)

def halfPair (s : State) : Mat16 := (1/2 : ℝ) • (K0 s+K1 s)
def thirdTriple (s : State) : Mat16 := (1/3 : ℝ) • (K0 s+K1 s+K2 s)

theorem gamma_symm (n : Block) : (gamma n)ᵀ = gamma n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.transpose_apply]

/-- Clifford square on all real directions, including non-unit ones. -/
theorem gamma_square (n : Block) : gamma n * gamma n = blockSq n • (1 : Mat16) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply,
      Matrix.one_apply, blockSq, Vec7.sq] <;> ring

theorem gamma_trace (n : Block) : Matrix.trace (gamma n) = 0 := by
  simp [Matrix.trace, Matrix.diag, gamma, Fin.sum_univ_succ] <;> ring

theorem rot_left (r : ℝ) (hr : r^2 = 3) : (rotMat r)ᵀ * rotMat r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> ring_nf <;> norm_num [hr]

theorem rot_right (r : ℝ) (hr : r^2 = 3) : rotMat r * (rotMat r)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ] <;> ring_nf <;> norm_num [hr]

theorem rot_coordinates (r : ℝ) (s : State) :
    rotMat r *ᵥ coordinates s = coordinates (rotate r s) := by
  funext i
  fin_cases i <;>
    simp [rotMat, coordinates, rotate, Vec7.scale, Vec7.add,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring_nf <;> simp

theorem conjugate_symm (r : ℝ) (n : Block) :
    ((rotMat r)ᵀ * gamma n * rotMat r)ᵀ = (rotMat r)ᵀ * gamma n * rotMat r := by
  simp [Matrix.transpose_mul, gamma_symm, mul_assoc]

theorem conjugate_square (r : ℝ) (hr : r^2 = 3) (n : Block) (hn : blockSq n = 1) :
    ((rotMat r)ᵀ * gamma n * rotMat r) * ((rotMat r)ᵀ * gamma n * rotMat r) = 1 := by
  have hg : gamma n * gamma n = 1 := by rw [gamma_square, hn, one_smul]
  calc
    _ = (rotMat r)ᵀ * (gamma n * (rotMat r * (rotMat r)ᵀ) * gamma n) * rotMat r := by
      simp only [mul_assoc]
    _ = 1 := by rw [rot_right r hr, mul_one, hg, mul_one, rot_left r hr]

theorem K0_square (s : State) (hs : IsUnitSource s) : K0 s * K0 s = 1 := by
  rw [K0, gamma_square, (hopf_unit s hs).1, one_smul]

theorem K1_square (s : State) (hs : IsUnitSource s) : K1 s * K1 s = 1 :=
  conjugate_square rho rho_sq (h1 s) (hopf_unit s hs).2.1

theorem K2_square (s : State) (hs : IsUnitSource s) : K2 s * K2 s = 1 :=
  conjugate_square (-rho) (by nlinarith only [rho_sq]) (h2 s) (hopf_unit s hs).2.2

theorem K0_symm (s : State) : (K0 s)ᵀ = K0 s := gamma_symm _
theorem K1_symm (s : State) : (K1 s)ᵀ = K1 s := conjugate_symm _ _
theorem K2_symm (s : State) : (K2 s)ᵀ = K2 s := conjugate_symm _ _

/-- Converting a real symmetric involution to the actual complex witness.
    No quantum positivity axiom is added. -/
def complexify (M : Mat16) : Matrix (Fin 16) (Fin 16) ℂ := Complex.ofRealHom.mapMatrix M

theorem complexify_hermitian (M : Mat16) (hM : Mᵀ = M) : (complexify M).IsHermitian := by
  change (complexify M)ᴴ = complexify M
  ext i j
  have h := congrArg (fun N : Mat16 => N i j) hM
  change M j i = M i j at h
  simp [complexify, Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, h]

theorem complexify_square (M : Mat16) (h : M*M = 1) : complexify M * complexify M = 1 := by
  unfold complexify
  rw [← map_mul, h, map_one]

/-- Factorisation I-K = BᴴB, B=(I-K)/√2, in ordinary complex mechanics. -/
theorem involution_defect_psd (K : Matrix (Fin 16) (Fin 16) ℂ)
    (hK : K.IsHermitian) (hSq : K*K = 1) : (1-K).PosSemidef := by
  let r : ℂ := (Real.sqrt (1/2 : ℝ) : ℂ)
  have hr : r*r = (1/2 : ℂ) := by
    change ((Real.sqrt (1/2 : ℝ) : ℂ) * (Real.sqrt (1/2 : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have hstar : star r = r := by simp [r]
  let D : Matrix (Fin 16) (Fin 16) ℂ := 1-K
  let B : Matrix (Fin 16) (Fin 16) ℂ := r • D
  have hD : Dᴴ = D := by simp [D, hK.eq]
  have hDD : D*D = (2:ℂ) • D := by
    calc
      D*D = 1 - K - K + K*K := by dsimp [D]; noncomm_ring
      _ = (2:ℂ) • D := by
        rw [hSq]
        ext i j
        simp [D, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply] <;> ring
  have hfact : Bᴴ * B = D := by
    dsimp [B]
    rw [Matrix.conjTranspose_smul, hstar, hD, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hr, hDD, smul_smul]
    norm_num
  change D.PosSemidef
  rw [← hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem W2_complex_psd (s : State) (hs : IsUnitSource s) : (complexify (W2 s)).PosSemidef := by
  have h0 := involution_defect_psd _ (complexify_hermitian _ (K0_symm s))
    (complexify_square _ (K0_square s hs))
  have h1 := involution_defect_psd _ (complexify_hermitian _ (K1_symm s))
    (complexify_square _ (K1_square s hs))
  simpa only [W2, complexify, map_add, map_sub, map_one] using h0.add h1

theorem W3_complex_psd (s : State) (hs : IsUnitSource s) : (complexify (W3 s)).PosSemidef := by
  have h2 := involution_defect_psd _ (complexify_hermitian _ (K2_symm s))
    (complexify_square _ (K2_square s hs))
  simpa only [W3, complexify, map_add, map_sub, map_one] using (W2_complex_psd s hs).add h2

/-- Direct quadratic evaluation of Γ(n) in the reordered coordinates. -/
theorem gamma_eval (n : Block) (v : State) :
    dotProduct (coordinates v) (gamma n *ᵥ coordinates v) =
      n.re*(h0 v).re + Vec7.dot n.im (h0 v).im + n.height*(h0 v).height := by
  simp [gamma, coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    h0, block0, fourier, c, t, d, xi, z, p, q,
    Vec7.sq, Vec7.dot, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale] <;> ring

theorem coordinates_sq (v : State) : dotProduct (coordinates v) (coordinates v) = sourceSq v := by
  simp [coordinates, dotProduct, Fin.sum_univ_succ, sourceSq, A, Vec7.sq] <;> ring

end
end MatrixWitness
end SedenionicHopf
