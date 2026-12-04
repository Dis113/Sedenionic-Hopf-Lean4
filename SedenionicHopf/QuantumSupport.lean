import SedenionicHopf.MatrixBridge

/-!
# Exact positive-density support condition

Theorem 6.2 and Corollary 6.3, support characterization.
For any selected subset of marked blocks we prove that matching all
real linear observation directions is equivalent to the complex density
matrix having range in the kernel of the associated witness. The proof
uses finite-dimensional positive-semidefinite matrix factorization and
the actual Clifford matrices, not an assumption that the density is real
or pure. The finite list of nine coordinate directions in each block
and the dimensions of the compatible faces are additional obligations.
-/
namespace SedenionicHopf
namespace QuantumSupport
open Matrix MatrixWitness Witness
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev CMat := Matrix (Fin 16) (Fin 16) ℂ

/-- Real expectation of a Hermitian observable. For Hermitian density
and observable the trace itself is real. -/
def expect {ι : Type*} [Fintype ι] (R C : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (R*C)).re

theorem expect_add {ι : Type*} [Fintype ι] (R C D : Matrix ι ι ℂ) :
    expect R (C+D)=expect R C+expect R D := by
  simp only [expect,mul_add,Matrix.trace_add,Complex.add_re]

theorem expect_sub {ι : Type*} [Fintype ι] (R C D : Matrix ι ι ℂ) :
    expect R (C-D)=expect R C-expect R D := by
  simp only [expect,mul_sub,Matrix.trace_sub,Complex.sub_re]

theorem expect_smul {ι : Type*} [Fintype ι] (R C : Matrix ι ι ℂ) (a : ℝ) :
    expect R ((a:ℂ) • C)=a*expect R C := by
  rw [expect,Matrix.mul_smul,Matrix.trace_smul]
  simp [expect,smul_eq_mul,Complex.mul_re]

theorem expect_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (hR : Matrix.trace R=1) : expect R 1=1 := by
  simp [expect,hR]

theorem expect_sum {ι κ : Type*} [Fintype ι] (R : Matrix ι ι ℂ)
    (J : Finset κ) (C : κ → Matrix ι ι ℂ) :
    expect R (∑ j ∈ J, C j)=∑ j ∈ J, expect R (C j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [expect]
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj,expect_add,ih,Finset.sum_insert hj]

/-- Trace of a Gram matrix is exactly the squared Frobenius norm. -/
theorem gram_trace_re {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    (Matrix.trace (Bᴴ*B)).re=∑ i, ∑ j, Complex.normSq (B j i) := by
  classical
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa using (congrArg Complex.re
    (Complex.normSq_eq_conj_mul_self (z := B j i))).symm

theorem gram_trace_zero_iff {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    (Matrix.trace (Bᴴ*B)).re=0 ↔ B=0 := by
  classical
  constructor
  · intro h
    rw [gram_trace_re] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (B j i))).mp h
    ext j i
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) => Complex.normSq_nonneg (B j i))).mp
      (hi i (Finset.mem_univ _))
    exact Complex.normSq_eq_zero.mp (hj j (Finset.mem_univ _))
  · rintro rfl
    simp

private theorem trace_factor {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace ((A*Aᴴ)*(Bᴴ*B))=Matrix.trace ((B*A)ᴴ*(B*A)) := by
  calc
    _ = Matrix.trace (A*(Aᴴ*(Bᴴ*B))) := by simp only [mul_assoc]
    _ = Matrix.trace ((Aᴴ*(Bᴴ*B))*A) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.conjTranspose_mul,mul_assoc]

/-- Positivity of the trace pairing of two positive matrices. -/
theorem expect_nonneg {ι : Type*} [Fintype ι] (R W : Matrix ι ι ℂ)
    (hR : R.PosSemidef) (hW : W.PosSemidef) : 0≤expect R W := by
  classical
  obtain ⟨A,hA⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hR
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hW
  have hC : R=Aᴴ*(Aᴴ)ᴴ := by simpa using hA
  rw [expect,hC,hB,trace_factor,gram_trace_re]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- Trace saturation is equivalent to the actual matrix product W R
being zero, hence to range(R) being contained in ker(W). -/
theorem expect_zero_iff {ι : Type*} [Fintype ι] (R W : Matrix ι ι ℂ)
    (hR : R.PosSemidef) (hW : W.PosSemidef) : expect R W=0 ↔ W*R=0 := by
  classical
  constructor
  · intro h
    obtain ⟨A,hA⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hR
    obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hW
    have hC : R=Aᴴ*(Aᴴ)ᴴ := by simpa using hA
    have hT : expect R W=(Matrix.trace ((B*Aᴴ)ᴴ*(B*Aᴴ))).re := by
      rw [expect,hC,hB,trace_factor]
    rw [hT] at h
    have hz := (gram_trace_zero_iff (B*Aᴴ)).mp h
    rw [hB,hC]
    calc
      _ = Bᴴ*(B*Aᴴ)*(Aᴴ)ᴴ := by simp only [mul_assoc]
      _ = 0 := by rw [hz]; simp
  · intro h
    rw [expect,Matrix.trace_mul_comm R W,h,Matrix.trace_zero]
    norm_num

theorem range_in_kernel_iff {ι : Type*} [Fintype ι] (R W : Matrix ι ι ℂ) :
    W*R=0 ↔ ∀ x : ι → ℂ, W *ᵥ (R *ᵥ x)=0 := by
  classical
  constructor
  · intro h x
    rw [Matrix.mulVec_mulVec,h,Matrix.zero_mulVec]
  · intro h
    ext i j
    have hh := congrFun (h (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at hh
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hh

def blockAdd (a b : Block) : Block :=
  ⟨a.re+b.re,Vec7.add a.im b.im,a.height+b.height⟩

theorem blockSq_add (a b : Block) :
    blockSq (blockAdd a b)=blockSq a+blockSq b+2*blockDot a b := by
  simp only [blockSq,blockAdd,blockDot,Vec7.add,Vec7.sq,Vec7.dot]
  ring

theorem blockDot_self (a : Block) : blockDot a a=blockSq a := by
  simp [blockDot,blockSq,Vec7.dot_self,pow_two]

theorem gamma_add (a b : Block) : gamma (blockAdd a b)=gamma a+gamma b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma,blockAdd,Vec7.add] <;> ring

/-- Polarization of the already verified Clifford square. -/
theorem gamma_anticomm (a b : Block) :
    gamma a * gamma b + gamma b * gamma a=(2*blockDot a b) • (1:Mat16) := by
  have h := gamma_square (blockAdd a b)
  rw [gamma_add,blockSq_add] at h
  have he : gamma a * gamma b + gamma b * gamma a =
      (gamma a+gamma b)*(gamma a+gamma b)-gamma a*gamma a-gamma b*gamma b := by
    noncomm_ring
  rw [he,h,gamma_square,gamma_square]
  ext i j
  simp [Matrix.smul_apply,Matrix.sub_apply] <;> ring

def conjR (r : ℝ) (M : Mat16) : Mat16 := (rotMat r)ᵀ*M*rotMat r

private theorem conjR_mul (r : ℝ) (hr : r^2=3) (A B : Mat16) :
    conjR r A * conjR r B=conjR r (A*B) := by
  unfold conjR
  calc
    _ = (rotMat r)ᵀ*A*(rotMat r*(rotMat r)ᵀ)*B*rotMat r := by simp only [mul_assoc]
    _ = _ := by rw [rot_right r hr,mul_one]; simp only [mul_assoc]

private theorem conjR_add (r : ℝ) (A B : Mat16) :
    conjR r (A+B)=conjR r A+conjR r B := by
  simp only [conjR,mul_add,add_mul]

private theorem conjR_scalar (r : ℝ) (hr : r^2=3) (a : ℝ) :
    conjR r (a • (1:Mat16))=a • (1:Mat16) := by
  unfold conjR
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,rot_left r hr]

theorem conjR_anticomm (r : ℝ) (hr : r^2=3) (a b : Block) :
    conjR r (gamma a)*conjR r (gamma b)+conjR r (gamma b)*conjR r (gamma a)=
      (2*blockDot a b) • (1:Mat16) := by
  rw [conjR_mul r hr,conjR_mul r hr,← conjR_add,gamma_anticomm,conjR_scalar r hr]

def realObs (j : Fin 3) (n : Block) : Mat16 :=
  ![gamma n,conjR rho (gamma n),conjR (-rho) (gamma n)] j

def target (j : Fin 3) (s : State) : Block := ![h0 s,h1 s,h2 s] j

def obs (j : Fin 3) (n : Block) : CMat := complexify (realObs j n)

def markK (j : Fin 3) (s : State) : CMat := obs j (target j s)

theorem realObs_anticomm (j : Fin 3) (a b : Block) :
    realObs j a * realObs j b + realObs j b * realObs j a =
      (2*blockDot a b) • (1:Mat16) := by
  fin_cases j
  · exact gamma_anticomm a b
  · exact conjR_anticomm rho rho_sq a b
  · exact conjR_anticomm (-rho) (by nlinarith only [rho_sq]) a b

private theorem complexify_smul (a : ℝ) (M : Mat16) :
    complexify (a • M)=(a:ℂ) • complexify M := by
  ext i j
  simp [complexify,Matrix.smul_apply,RingHom.mapMatrix_apply,smul_eq_mul,Complex.ofReal_mul]

theorem obs_anticomm (j : Fin 3) (a b : Block) :
    obs j a * obs j b + obs j b * obs j a =
      ((2*blockDot a b:ℝ):ℂ) • (1:CMat) := by
  calc
    _ = complexify (realObs j a * realObs j b + realObs j b * realObs j a) := by
      simp only [obs,complexify,map_add,map_mul]
    _ = _ := by rw [realObs_anticomm,complexify_smul]; simp only [complexify,map_one]

theorem target_unit (j : Fin 3) (s : State) (hs : IsUnitSource s) :
    blockSq (target j s)=1 := by
  fin_cases j
  · exact (hopf_unit s hs).1
  · exact (hopf_unit s hs).2.1
  · exact (hopf_unit s hs).2.2

theorem markK_hermitian (j : Fin 3) (s : State) : (markK j s).IsHermitian := by
  fin_cases j
  · exact complexify_hermitian _ (K0_symm s)
  · exact complexify_hermitian _ (K1_symm s)
  · exact complexify_hermitian _ (K2_symm s)

theorem markK_square (j : Fin 3) (s : State) (hs : IsUnitSource s) :
    markK j s * markK j s=1 := by
  fin_cases j
  · exact complexify_square _ (K0_square s hs)
  · exact complexify_square _ (K1_square s hs)
  · exact complexify_square _ (K2_square s hs)

theorem defect_psd (j : Fin 3) (s : State) (hs : IsUnitSource s) :
    (1-markK j s).PosSemidef :=
  involution_defect_psd _ (markK_hermitian j s) (markK_square j s hs)

def selectedWitness (J : Finset (Fin 3)) (s : State) : CMat :=
  ∑ j ∈ J, (1-markK j s)

theorem selectedWitness_psd (J : Finset (Fin 3)) (s : State) (hs : IsUnitSource s) :
    (selectedWitness J s).PosSemidef := by
  classical
  unfold selectedWitness
  induction J using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0:CMat).PosSemidef)
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj]
    exact (defect_psd j s hs).add ih

/-- A Hermitian density supported on the +1 eigenspace of K
has the prescribed expectation of every Clifford direction C. -/
theorem expectation_of_fixed (R K C : CMat) (y : ℝ)
    (hR : R.IsHermitian) (ht : Matrix.trace R=1)
    (hK : K.IsHermitian) (hKR : K*R=R)
    (hanti : K*C+C*K=((2*y:ℝ):ℂ) • (1:CMat)) :
    expect R C=y := by
  have hRK : R*K=R := by
    have h := congrArg Matrix.conjTranspose hKR
    simpa only [Matrix.conjTranspose_mul,hR.eq,hK.eq] using h
  have h1 : expect R (K*C)=expect R C := by
    simp only [expect,← mul_assoc,hRK]
  have h2 : expect R (C*K)=expect R C := by
    unfold expect
    rw [← mul_assoc,Matrix.trace_mul_comm (R*C) K,← mul_assoc,hKR]
  have h := congrArg (expect R) hanti
  rw [expect_add,h1,h2,expect_smul,expect_one R ht] at h
  linarith

/-- All real linear directions of the selected marked blocks match.
These directions contain the manuscript's coordinate directions. -/
def Matches (J : Finset (Fin 3)) (s : State) (R : CMat) : Prop :=
  ∀ j ∈ J, ∀ n : Block, expect R (obs j n)=blockDot (target j s) n

/-- The support condition for arbitrary complex positive trace-one
densities and every subset of marked blocks. -/
theorem exact_support (J : Finset (Fin 3)) (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    Matches J s R ↔ selectedWitness J s * R=0 := by
  classical
  rw [← expect_zero_iff R _ hR (selectedWitness_psd J s hs)]
  change Matches J s R ↔ expect R (selectedWitness J s)=0
  rw [selectedWitness,expect_sum]
  constructor
  · intro hm
    apply Finset.sum_eq_zero
    intro j hj
    rw [expect_sub,expect_one R ht]
    change 1-expect R (obs j (target j s))=0
    rw [hm j hj,blockDot_self,target_unit j s hs,sub_self]
  · intro hz j hj n
    have hzj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      expect_nonneg R _ hR (defect_psd k s hs))).mp hz j hj
    have hfix := (expect_zero_iff R _ hR (defect_psd j s hs)).mp hzj
    rw [sub_mul,one_mul,sub_eq_zero] at hfix
    exact expectation_of_fixed R (markK j s) (obs j n) (blockDot (target j s) n)
      hR.isHermitian ht (markK_hermitian j s) hfix.symm
      (obs_anticomm j (target j s) n)

theorem selectedWitness_all (s : State) :
    selectedWitness (Finset.univ : Finset (Fin 3)) s=complexify (W3 s) := by
  rw [selectedWitness,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (1-complexify (K0 s))+((1-complexify (K1 s))+(1-complexify (K2 s)))=_
  simp only [W3,W2,complexify,map_add,map_sub,map_one,add_assoc]

theorem selectedWitness_pair01 (s : State) :
    selectedWitness ({0,1} : Finset (Fin 3)) s=complexify (W2 s) := by
  rw [selectedWitness,Finset.sum_insert (by decide : (0:Fin 3) ∉ ({1}:Finset (Fin 3))),
    Finset.sum_singleton]
  change (1-complexify (K0 s))+(1-complexify (K1 s))=_
  simp only [W2,complexify,map_add,map_sub,map_one]

theorem triple_support (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    Matches Finset.univ s R ↔ complexify (W3 s)*R=0 := by
  rw [← selectedWitness_all]
  exact exact_support _ s hs R hR ht

theorem pair01_support (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    Matches {0,1} s R ↔ complexify (W2 s)*R=0 := by
  rw [← selectedWitness_pair01]
  exact exact_support _ s hs R hR ht

end
end QuantumSupport
end SedenionicHopf
