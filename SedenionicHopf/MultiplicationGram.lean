import SedenionicHopf.MatrixWitness

/-!
# Multiplication Gram reconstruction (Theorem 11.1)

Actual Cayley–Dickson multiplication in the convention of equation (2.1),
using the audited imaginary octonion cross product. All matrix identities
are proved on the real coordinates, with no imported multiplication
eigenvalue formula. The oriented bivector recovery and exact secant
norm identity are included. Optimal secant and unrestricted noise
constants require additional norm inequalities.
-/
namespace SedenionicHopf
namespace MultiplicationGram
open Matrix MatrixWitness
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure Oct where
  re : ℝ
  im : Vec7

def octMul (a b : Oct) : Oct :=
  ⟨a.re*b.re-Vec7.dot a.im b.im,
    Vec7.add (Vec7.add (Vec7.scale a.re b.im) (Vec7.scale b.re a.im))
      (Vec7.cross a.im b.im)⟩
def octConj (a : Oct) : Oct := ⟨a.re,Vec7.scale (-1) a.im⟩
def octAdd (a b : Oct) : Oct := ⟨a.re+b.re,Vec7.add a.im b.im⟩
def octSub (a b : Oct) : Oct := ⟨a.re-b.re,Vec7.sub a.im b.im⟩

/-- (a,b)(c,d) = (ac - conjugate(d)b, da + b conjugate(c)). -/
def sedMul (s x : State) : State :=
  let a : Oct := ⟨s.a,s.u⟩
  let b : Oct := ⟨s.b,s.v⟩
  let c : Oct := ⟨x.a,x.u⟩
  let d : Oct := ⟨x.b,x.v⟩
  let h := octSub (octMul a c) (octMul (octConj d) b)
  let k := octAdd (octMul d a) (octMul b (octConj c))
  ⟨h.re,k.re,h.im,k.im⟩

/-- Explicit left multiplication matrix in coordinates
(a,b,u1,...,u7,v1,...,v7). Its action is checked below. -/
def leftMul (s : State) : Mat16 :=
  !![s.a, (-s.b), (-s.u.x1), (-s.u.x2), (-s.u.x3), (-s.u.x4), (-s.u.x5), (-s.u.x6), (-s.u.x7), (-s.v.x1), (-s.v.x2), (-s.v.x3), (-s.v.x4), (-s.v.x5), (-s.v.x6), (-s.v.x7);
    s.b, s.a, s.v.x1, s.v.x2, s.v.x3, s.v.x4, s.v.x5, s.v.x6, s.v.x7, (-s.u.x1), (-s.u.x2), (-s.u.x3), (-s.u.x4), (-s.u.x5), (-s.u.x6), (-s.u.x7);
    s.u.x1, (-s.v.x1), s.a, (-s.u.x3), s.u.x2, (-s.u.x5), s.u.x4, s.u.x7, (-s.u.x6), s.b, s.v.x3, (-s.v.x2), s.v.x5, (-s.v.x4), (-s.v.x7), s.v.x6;
    s.u.x2, (-s.v.x2), s.u.x3, s.a, (-s.u.x1), (-s.u.x6), (-s.u.x7), s.u.x4, s.u.x5, (-s.v.x3), s.b, s.v.x1, s.v.x6, s.v.x7, (-s.v.x4), (-s.v.x5);
    s.u.x3, (-s.v.x3), (-s.u.x2), s.u.x1, s.a, (-s.u.x7), s.u.x6, (-s.u.x5), s.u.x4, s.v.x2, (-s.v.x1), s.b, s.v.x7, (-s.v.x6), s.v.x5, (-s.v.x4);
    s.u.x4, (-s.v.x4), s.u.x5, s.u.x6, s.u.x7, s.a, (-s.u.x1), (-s.u.x2), (-s.u.x3), (-s.v.x5), (-s.v.x6), (-s.v.x7), s.b, s.v.x1, s.v.x2, s.v.x3;
    s.u.x5, (-s.v.x5), (-s.u.x4), s.u.x7, (-s.u.x6), s.u.x1, s.a, s.u.x3, (-s.u.x2), s.v.x4, (-s.v.x7), s.v.x6, (-s.v.x1), s.b, (-s.v.x3), s.v.x2;
    s.u.x6, (-s.v.x6), (-s.u.x7), (-s.u.x4), s.u.x5, s.u.x2, (-s.u.x3), s.a, s.u.x1, s.v.x7, s.v.x4, (-s.v.x5), (-s.v.x2), s.v.x3, s.b, (-s.v.x1);
    s.u.x7, (-s.v.x7), s.u.x6, (-s.u.x5), (-s.u.x4), s.u.x3, s.u.x2, (-s.u.x1), s.a, (-s.v.x6), s.v.x5, s.v.x4, (-s.v.x3), (-s.v.x2), s.v.x1, s.b;
    s.v.x1, s.u.x1, (-s.b), s.v.x3, (-s.v.x2), s.v.x5, (-s.v.x4), (-s.v.x7), s.v.x6, s.a, s.u.x3, (-s.u.x2), s.u.x5, (-s.u.x4), (-s.u.x7), s.u.x6;
    s.v.x2, s.u.x2, (-s.v.x3), (-s.b), s.v.x1, s.v.x6, s.v.x7, (-s.v.x4), (-s.v.x5), (-s.u.x3), s.a, s.u.x1, s.u.x6, s.u.x7, (-s.u.x4), (-s.u.x5);
    s.v.x3, s.u.x3, s.v.x2, (-s.v.x1), (-s.b), s.v.x7, (-s.v.x6), s.v.x5, (-s.v.x4), s.u.x2, (-s.u.x1), s.a, s.u.x7, (-s.u.x6), s.u.x5, (-s.u.x4);
    s.v.x4, s.u.x4, (-s.v.x5), (-s.v.x6), (-s.v.x7), (-s.b), s.v.x1, s.v.x2, s.v.x3, (-s.u.x5), (-s.u.x6), (-s.u.x7), s.a, s.u.x1, s.u.x2, s.u.x3;
    s.v.x5, s.u.x5, s.v.x4, (-s.v.x7), s.v.x6, (-s.v.x1), (-s.b), (-s.v.x3), s.v.x2, s.u.x4, (-s.u.x7), s.u.x6, (-s.u.x1), s.a, (-s.u.x3), s.u.x2;
    s.v.x6, s.u.x6, s.v.x7, s.v.x4, (-s.v.x5), (-s.v.x2), s.v.x3, (-s.b), (-s.v.x1), s.u.x7, s.u.x4, (-s.u.x5), (-s.u.x2), s.u.x3, s.a, (-s.u.x1);
    s.v.x7, s.u.x7, (-s.v.x6), s.v.x5, s.v.x4, (-s.v.x3), (-s.v.x2), s.v.x1, (-s.b), (-s.u.x6), s.u.x5, s.u.x4, (-s.u.x3), (-s.u.x2), s.u.x1, s.a]

theorem leftMul_action (s x : State) :
    leftMul s *ᵥ coordinates x=coordinates (sedMul s x) := by
  funext i
  fin_cases i <;>
    simp [leftMul,coordinates,sedMul,octMul,octConj,octAdd,octSub,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ,Vec7.dot,Vec7.cross,Vec7.scale,Vec7.add,Vec7.sub] <;> ring

abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℝ

def coord7 (w : Vec7) : Fin 7 → ℝ :=
  ![w.x1,w.x2,w.x3,w.x4,w.x5,w.x6,w.x7]

/-- Matrix of x ↦ w × x. -/
def JMat (w : Vec7) : Mat7 :=
  !![0, (-w.x3), w.x2, (-w.x5), w.x4, w.x7, (-w.x6);
    w.x3, 0, (-w.x1), (-w.x6), (-w.x7), w.x4, w.x5;
    (-w.x2), w.x1, 0, (-w.x7), w.x6, (-w.x5), w.x4;
    w.x5, w.x6, w.x7, 0, (-w.x1), (-w.x2), (-w.x3);
    (-w.x4), w.x7, (-w.x6), w.x1, 0, w.x3, (-w.x2);
    (-w.x7), (-w.x4), w.x5, w.x2, (-w.x3), 0, w.x1;
    w.x6, (-w.x5), (-w.x4), w.x3, w.x2, (-w.x1), 0]

def wedgeMat (u v : Vec7) : Mat7 :=
  fun i j => coord7 u i*coord7 v j-coord7 v i*coord7 u j

def kappa (D : Mat7) : Vec7 :=
  ⟨D 1 2 + D 3 4 - D 5 6,
    -D 0 2 + D 3 5 + D 4 6,
    D 0 1 + D 3 6 - D 4 5,
    -D 0 4 - D 1 5 - D 2 6,
    D 0 3 - D 1 6 + D 2 5,
    D 0 6 + D 1 3 - D 2 4,
    -D 0 5 + D 1 4 + D 2 3⟩

theorem JMat_action (w x : Vec7) :
    JMat w *ᵥ coord7 x=coord7 (Vec7.cross w x) := by
  funext i
  fin_cases i <;> simp [JMat,coord7,Vec7.cross,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ] <;> ring

theorem JMat_skew (w : Vec7) : (JMat w)ᵀ = -JMat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JMat,Matrix.transpose_apply] <;> ring

theorem JMat_add (u v : Vec7) : JMat (Vec7.add u v)=JMat u+JMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JMat,Vec7.add] <;> ring

theorem JMat_scale (a : ℝ) (u : Vec7) :
    JMat (Vec7.scale a u)=a • JMat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JMat,Vec7.scale,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem kappa_add (B D : Mat7) : kappa (B+D)=Vec7.add (kappa B) (kappa D) := by
  apply Vec7.ext <;> simp [kappa,Vec7.add] <;> ring

theorem kappa_scale (a : ℝ) (D : Mat7) : kappa (a • D)=Vec7.scale a (kappa D) := by
  apply Vec7.ext <;> simp [kappa,Vec7.scale,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem kappa_wedge (u v : Vec7) : kappa (wedgeMat u v)=Vec7.cross u v := by
  apply Vec7.ext <;> simp [kappa,wedgeMat,coord7,Vec7.cross] <;> ring

theorem kappa_J (w : Vec7) : kappa (JMat w)=Vec7.scale (-3) w := by
  apply Vec7.ext <;> simp [kappa,JMat,Vec7.scale] <;> ring

def associator (u x v : Vec7) : Oct :=
  octSub (octMul (octMul ⟨0,u⟩ ⟨0,x⟩) ⟨0,v⟩)
    (octMul ⟨0,u⟩ (octMul ⟨0,x⟩ ⟨0,v⟩))

def assocMat (u v : Vec7) : Mat7 :=
  (-2:ℝ) • (JMat (Vec7.cross u v)+wedgeMat u v)

theorem associator_scalar_zero (u x v : Vec7) : (associator u x v).re=0 := by
  simp [associator,octMul,octSub,Vec7.dot,Vec7.cross,Vec7.add,Vec7.scale] <;> ring

/-- The actual imaginary associator is -2(J_(u×v) + u∧v). -/
theorem associator_action (u x v : Vec7) :
    assocMat u v *ᵥ coord7 x=coord7 (associator u x v).im := by
  funext i
  fin_cases i <;> simp [assocMat,JMat,wedgeMat,coord7,associator,octMul,octSub,
    Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale,Matrix.mulVec,dotProduct,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

def gram (s : State) : Mat16 := (leftMul s)ᵀ*leftMul s

def correction (u v : Vec7) : Mat16 :=
  let C := assocMat u v
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 0 0, C 0 1, C 0 2, C 0 3, C 0 4, C 0 5, C 0 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 1 0, C 1 1, C 1 2, C 1 3, C 1 4, C 1 5, C 1 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 2 0, C 2 1, C 2 2, C 2 3, C 2 4, C 2 5, C 2 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 3 0, C 3 1, C 3 2, C 3 3, C 3 4, C 3 5, C 3 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 4 0, C 4 1, C 4 2, C 4 3, C 4 4, C 4 5, C 4 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 5 0, C 5 1, C 5 2, C 5 3, C 5 4, C 5 5, C 5 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, C 6 0, C 6 1, C 6 2, C 6 3, C 6 4, C 6 5, C 6 6;
    0, 0, (-C 0 0), (-C 0 1), (-C 0 2), (-C 0 3), (-C 0 4), (-C 0 5), (-C 0 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 1 0), (-C 1 1), (-C 1 2), (-C 1 3), (-C 1 4), (-C 1 5), (-C 1 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 2 0), (-C 2 1), (-C 2 2), (-C 2 3), (-C 2 4), (-C 2 5), (-C 2 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 3 0), (-C 3 1), (-C 3 2), (-C 3 3), (-C 3 4), (-C 3 5), (-C 3 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 4 0), (-C 4 1), (-C 4 2), (-C 4 3), (-C 4 4), (-C 4 5), (-C 4 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 5 0), (-C 5 1), (-C 5 2), (-C 5 3), (-C 5 4), (-C 5 5), (-C 5 6), 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-C 6 0), (-C 6 1), (-C 6 2), (-C 6 3), (-C 6 4), (-C 6 5), (-C 6 6), 0, 0, 0, 0, 0, 0, 0]

/-- Equation (11.1), first on all real sources without normalization. -/
theorem gram_exact (s : State) :
    gram s=sourceSq s • (1:Mat16)+correction s.u s.v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,leftMul,correction,assocMat,JMat,wedgeMat,coord7,sourceSq,A,
      Vec7.sq,Vec7.cross,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem gram_unit (s : State) (hs : IsUnitSource s) :
    gram s=1+correction s.u s.v := by
  change sourceSq s=1 at hs
  rw [gram_exact,hs,one_smul]

def uIndex (i : Fin 7) : Fin 16 := ⟨i.val+2,by omega⟩
def vIndex (i : Fin 7) : Fin 16 := ⟨i.val+9,by omega⟩
def extract (M : Mat16) : Mat7 := fun i j => M (uIndex i) (vIndex j)

theorem gram_extract (s : State) : extract (gram s)=assocMat s.u s.v := by
  rw [gram_exact]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extract,uIndex,vIndex,correction,Matrix.one_apply,Matrix.smul_apply]

theorem kappa_assoc (u v : Vec7) :
    kappa (assocMat u v)=Vec7.scale 4 (Vec7.cross u v) := by
  rw [assocMat,kappa_scale,kappa_add,kappa_J,kappa_wedge]
  apply Vec7.ext <;> simp [Vec7.scale,Vec7.add] <;> ring

/-- The two exceptional linear projections, in the normalization of (11.2).
Orthogonality of this decomposition is not used for inversion. -/
def P7 (D : Mat7) : Mat7 := (-1/3:ℝ) • JMat (kappa D)
def P14 (D : Mat7) : Mat7 := D-P7 D

theorem P7_on_J (w : Vec7) : P7 (JMat w)=JMat w := by
  rw [P7,kappa_J,JMat_scale,smul_smul]
  norm_num

theorem P7_idempotent (D : Mat7) : P7 (P7 D)=P7 D := by
  have h : P7 D=JMat (Vec7.scale (-1/3) (kappa D)) := by rw [JMat_scale,P7]
  rw [h,P7_on_J]

theorem assoc_exceptional_split (u v : Vec7) :
    assocMat u v=(4:ℝ) • P7 (wedgeMat u v)-(2:ℝ) • P14 (wedgeMat u v) := by
  unfold P14 P7
  rw [kappa_wedge,assocMat]
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.add_apply] <;> ring

theorem assoc_inversion (u v : Vec7) :
    wedgeMat u v=(1/4:ℝ) • P7 (assocMat u v)-(1/2:ℝ) • P14 (assocMat u v) := by
  unfold P14 P7
  rw [kappa_assoc,JMat_scale]
  rw [assocMat]
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.add_apply] <;> ring

theorem recover_bivector (s : State) :
    wedgeMat s.u s.v=(1/4:ℝ) • P7 (extract (gram s))-(1/2:ℝ) • P14 (extract (gram s)) := by
  rw [gram_extract]
  exact assoc_inversion s.u s.v

theorem recover_axis (s : State) :
    z s=Vec7.scale (-1/2) (kappa (extract (gram s))) := by
  rw [gram_extract,kappa_assoc,z]
  apply Vec7.ext <;> simp [Vec7.scale] <;> ring

theorem gram_same_iff_bivector (s t : State) (hs : IsUnitSource s) (ht : IsUnitSource t) :
    gram s=gram t ↔ wedgeMat s.u s.v=wedgeMat t.u t.v := by
  constructor
  · intro h
    rw [recover_bivector s,recover_bivector t,h]
  · intro h
    have hm : Vec7.cross s.u s.v=Vec7.cross t.u t.v := by
      rw [← kappa_wedge,← kappa_wedge,h]
    have hc : assocMat s.u s.v=assocMat t.u t.v := by rw [assocMat,assocMat,h,hm]
    rw [gram_unit s hs,gram_unit t ht]
    unfold correction
    rw [hc]

def hsSq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  ∑ i,∑ j,(M i j)^2
def bivSq (D : Mat7) : ℝ := hsSq D/2

theorem correction_distance (u v x y : Vec7) :
    hsSq (correction u v-correction x y)=2*hsSq (assocMat u v-assocMat x y) := by
  simp [hsSq,correction,Matrix.sub_apply,Fin.sum_univ_succ] <;> ring

theorem associator_distance (u v x y : Vec7) :
    hsSq (assocMat u v-assocMat x y)=
      8*(bivSq (wedgeMat u v-wedgeMat x y)+Vec7.sq (Vec7.sub (Vec7.cross u v) (Vec7.cross x y))) := by
  simp [hsSq,bivSq,assocMat,JMat,wedgeMat,coord7,Vec7.sq,Vec7.sub,Vec7.cross,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

/-- Exact Hilbert–Schmidt secant identity (11.3). -/
theorem gram_distance (s t : State) (hs : IsUnitSource s) (ht : IsUnitSource t) :
    hsSq (gram s-gram t)=4*(bivSq ((2:ℝ) • wedgeMat s.u s.v-(2:ℝ) • wedgeMat t.u t.v)
      +Vec7.sq (Vec7.sub (z s) (z t))) := by
  rw [gram_unit s hs,gram_unit t ht,add_sub_add_left_eq_sub,
    correction_distance,associator_distance]
  simp [bivSq,hsSq,z,Vec7.sq,Vec7.sub,Vec7.scale,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ] <;> ring

end
end MultiplicationGram
end SedenionicHopf
