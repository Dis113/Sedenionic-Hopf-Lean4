import SedenionicHopf.QuantumSupport

/-!
# The finite list of nine observations per block

This module connects the all-directions compatibility predicate to the
actual coordinate measurements of (6.3) and (6.6). No additional
measurements are required. It also proves the Clifford compression
identity (6.7).
-/
namespace SedenionicHopf
namespace FiniteMeasurements
open Matrix MatrixWitness QuantumSupport Witness
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev D9 := Fin 9 → ℝ

def ofDir (x : D9) : Block :=
  ⟨x 0,⟨x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩,x 8⟩

def toDir (n : Block) : D9 :=
  ![n.re,n.im.x1,n.im.x2,n.im.x3,n.im.x4,n.im.x5,n.im.x6,n.im.x7,n.height]

@[simp] theorem of_toDir (n : Block) : ofDir (toDir n)=n := by
  apply Block.ext
  · rfl
  · apply Vec7.ext <;> rfl
  · rfl

@[simp] theorem to_ofDir (x : D9) : toDir (ofDir x)=x := by
  funext i
  fin_cases i <;> rfl

def basisDir (i : Fin 9) : Block := ofDir (Pi.basisFun ℝ (Fin 9) i)

def scaleBlock (a : ℝ) (n : Block) : Block :=
  ⟨a*n.re,Vec7.scale a n.im,a*n.height⟩

theorem ofDir_add (x y : D9) : ofDir (x+y)=blockAdd (ofDir x) (ofDir y) := rfl
theorem ofDir_smul (a : ℝ) (x : D9) : ofDir (a • x)=scaleBlock a (ofDir x) := rfl

theorem gamma_scale (a : ℝ) (n : Block) :
    gamma (scaleBlock a n)=a • gamma n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma,scaleBlock,Vec7.scale,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem realObs_add (j : Fin 3) (a b : Block) :
    realObs j (blockAdd a b)=realObs j a+realObs j b := by
  fin_cases j <;> simp [realObs,conjR,gamma_add,mul_add,add_mul]

theorem realObs_scale (j : Fin 3) (a : ℝ) (n : Block) :
    realObs j (scaleBlock a n)=a • realObs j n := by
  fin_cases j <;> simp [realObs,conjR,gamma_scale,Matrix.mul_smul,Matrix.smul_mul]

theorem obs_add (j : Fin 3) (a b : Block) :
    obs j (blockAdd a b)=obs j a+obs j b := by
  unfold obs
  rw [realObs_add]
  simp only [complexify,map_add]

theorem obs_scale (j : Fin 3) (a : ℝ) (n : Block) :
    obs j (scaleBlock a n)=(a:ℂ) • obs j n := by
  unfold obs
  rw [realObs_scale]
  ext i k
  simp [complexify,Matrix.smul_apply,RingHom.mapMatrix_apply,smul_eq_mul,Complex.ofReal_mul]

theorem real_smul_matrix (a : ℝ) (M : CMat) : a • M = (a:ℂ) • M := by
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

/-- Observable assignment and expectation are linear in the nine real
direction coordinates. -/
def observationLin (j : Fin 3) : D9 →ₗ[ℝ] CMat where
  toFun x := obs j (ofDir x)
  map_add' x y := by rw [ofDir_add,obs_add]
  map_smul' a x := by
    rw [ofDir_smul,obs_scale,real_smul_matrix]
    rfl

def expectationLin (R : CMat) : CMat →ₗ[ℝ] ℝ where
  toFun M := expect R M
  map_add' M N := expect_add R M N
  map_smul' a M := by
    rw [real_smul_matrix,expect_smul]
    rfl

def targetLin (n : Block) : D9 →ₗ[ℝ] ℝ where
  toFun x := blockDot n (ofDir x)
  map_add' x y := by simp [blockDot,ofDir,Vec7.dot,Pi.add_apply] <;> ring
  map_smul' a x := by simp [blockDot,ofDir,Vec7.dot,Pi.smul_apply,smul_eq_mul] <;> ring

def CoordMatches (J : Finset (Fin 3)) (s : State) (R : CMat) : Prop :=
  ∀ j ∈ J, ∀ i : Fin 9,
    expect R (obs j (basisDir i))=blockDot (target j s) (basisDir i)

/-- The nine coordinate directions in each selected block suffice. -/
theorem coord_matches_iff (J : Finset (Fin 3)) (s : State) (R : CMat) :
    CoordMatches J s R ↔ Matches J s R := by
  constructor
  · intro hm j hj n
    have hL : (expectationLin R).comp (observationLin j)=targetLin (target j s) := by
      apply (Pi.basisFun ℝ (Fin 9)).ext
      intro i
      exact hm j hj i
    have h := LinearMap.congr_fun hL (toDir n)
    change expect R (obs j (ofDir (toDir n)))=blockDot (target j s) (ofDir (toDir n)) at h
    simpa only [of_toDir] using h
  · intro hm j hj i
    exact hm j hj (basisDir i)

theorem basis_target_coord (n : Block) (i : Fin 9) :
    blockDot n (basisDir i)=toDir n i := by
  fin_cases i <;>
    simp [basisDir,Pi.basisFun_apply,ofDir,toDir,blockDot,Vec7.dot,Pi.single_apply]

theorem literal_measurement_iff (J : Finset (Fin 3)) (s : State) (R : CMat) :
    (∀ j ∈ J, ∀ i : Fin 9, expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ Matches J s R := by
  rw [← coord_matches_iff]
  simp only [CoordMatches,basis_target_coord]

theorem finite_exact_support (J : Finset (Fin 3)) (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ J, ∀ i : Fin 9, expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ selectedWitness J s * R=0 :=
  (literal_measurement_iff J s R).trans (exact_support J s hs R hR ht)

/-- Abstract compression for an involution and its Clifford anticommutator. -/
theorem involution_compression (K C : CMat) (y : ℂ)
    (hK : K*K=1) (hanti : K*C+C*K=(2*y) • (1:CMat)) :
    let P : CMat := (1/2:ℂ) • (1+K)
    P*C*P=y • P := by
  dsimp only
  have hKC : K*C*K=(2*y) • K-C := by
    have h := congrArg (fun M : CMat => M*K) hanti
    dsimp only at h
    rw [add_mul,mul_assoc C K K,hK,mul_one,Matrix.smul_mul,one_mul] at h
    exact eq_sub_of_add_eq h
  calc
    _ = (1/4:ℂ) • ((1+K)*C*(1+K)) := by
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      norm_num
    _ = (1/4:ℂ) • (C+(K*C+C*K)+K*C*K) := by
      congr 1
      noncomm_ring
    _ = _ := by
      rw [hanti,hKC]
      ext i j
      simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      ring

def plusProjection (j : Fin 3) (s : State) : CMat :=
  (1/2:ℂ) • (1+markK j s)

/-- Equation (6.7) for every observation direction. -/
theorem marked_compression (j : Fin 3) (s : State) (hs : IsUnitSource s) (n : Block) :
    plusProjection j s * obs j n * plusProjection j s =
      (blockDot (target j s) n:ℂ) • plusProjection j s := by
  apply involution_compression (markK j s) (obs j n) (blockDot (target j s) n:ℂ)
    (markK_square j s hs)
  simpa only [markK,Complex.ofReal_mul,Complex.ofReal_ofNat] using obs_anticomm j (target j s) n

theorem plusProjection_idempotent (j : Fin 3) (s : State) (hs : IsUnitSource s) :
    plusProjection j s * plusProjection j s=plusProjection j s := by
  unfold plusProjection
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (1+markK j s)*(1+markK j s)=(2:ℂ) • (1+markK j s) := by
    calc
      _ = 1+markK j s+markK j s+markK j s*markK j s := by noncomm_ring
      _ = _ := by
        rw [markK_square j s hs]
        ext i k
        simp [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply] <;> ring
  rw [h,smul_smul]
  norm_num

end
end FiniteMeasurements
end SedenionicHopf
