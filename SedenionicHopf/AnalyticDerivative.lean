import SedenionicHopf.JacobianRank

/-!
# Analytic derivative of the marked Hopf system

The already audited JacobianRank module proves ranks of the explicit
linear variation. Here the variation is identified with the Fréchet
derivative of the actual quadratic Fourier map. We also pass to the
three original marked observations and each of the three pairs, with
no rank or injectivity assumption on the intermediate Fourier map.
The tangent space is represented by the kernel of the source norm's
linear variation, in the coordinates of the unit sphere.
-/
namespace SedenionicHopf
namespace AnalyticDerivative
open DirectionalKernel JacobianRank
open Module
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
-- Nested products of 16 and 25 real coordinates require more than the
-- default 128 instances when synthesizing modules of linear maps.
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

def fourierMap (x : Ambient) : Obs := packF (fourier (unpack16 x))

/-- The first variation is bilinear in the base point and the direction. -/
def jacOuter : Ambient →ₗ[ℝ] (Ambient →ₗ[ℝ] Obs) where
  toFun x := jac (unpack16 x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    repeat' apply Prod.ext
    all_goals simp [jac,packF,pack7,variation,unpack16,unpack7,Vec7.dot,Vec7.cross,
      Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    repeat' apply Prod.ext
    all_goals simp [jac,packF,pack7,variation,unpack16,unpack7,Vec7.dot,Vec7.cross,
      Vec7.add,Vec7.sub,Vec7.scale,smul_eq_mul] <;> ring

def bil : Ambient →L[ℝ] (Ambient →L[ℝ] Obs) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Ambient →ₗ[ℝ] Obs) ≃ₗ[ℝ] (Ambient →L[ℝ] Obs)).toLinearMap.comp jacOuter)

theorem bil_apply (x y : Ambient) : bil x y = jac (unpack16 x) y := rfl

theorem bil_symm (x y : Ambient) : bil x y = bil y x := by
  rw [bil_apply,bil_apply]
  repeat' apply Prod.ext
  all_goals simp [jac,packF,pack7,variation,unpack16,unpack7,
    Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring

theorem bil_self (x : Ambient) : bil x x = (2:ℝ) • fourierMap x := by
  rw [bil_apply]
  repeat' apply Prod.ext
  all_goals simp [jac,fourierMap,packF,pack7,variation,unpack16,unpack7,
    fourier,c,t,d,xi,z,p,q,Vec7.sq,Vec7.dot,Vec7.cross,Vec7.add,
    Vec7.sub,Vec7.scale,smul_eq_mul] <;> ring

/-- This is a genuine Fréchet derivative, not only a formal variation. -/
theorem hasFDerivAt_fourier (x : Ambient) : HasFDerivAt fourierMap (bil x) x := by
  let B : Ambient →L[ℝ] (Ambient →L[ℝ] Obs) := (1/2:ℝ) • bil
  have hb (a b : Ambient) : B a b = (1/2:ℝ) • bil a b := by
    simp [B,ContinuousLinearMap.smul_apply]
  have hf : fourierMap = (fun y : Ambient => B y y) := by
    funext y
    rw [hb,bil_self,smul_smul]
    norm_num
  have h := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  rw [hf]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  change B x y + B y x = bil x y
  rw [hb,hb,bil_symm y x,← add_smul]
  norm_num

theorem fderiv_fourier (x : Ambient) : fderiv ℝ fourierMap x = bil x :=
  (hasFDerivAt_fourier x).fderiv

abbrev BlockCoords := ℝ × V7 × ℝ
abbrev TripleCoords := BlockCoords × BlockCoords × BlockCoords
abbrev PairCoords := BlockCoords × BlockCoords

def packB (b : Block) : BlockCoords := (b.re,pack7 b.im,b.height)
def unpackB (b : BlockCoords) : Block := ⟨b.1,unpack7 b.2.1,b.2.2⟩
theorem packB_injective : Function.Injective packB := by
  intro a b h
  have hinv (v : Block) : unpackB (packB v)=v := by cases v; rfl
  simpa only [hinv] using congrArg unpackB h

def mark0 : Obs →ₗ[ℝ] BlockCoords where
  toFun f := packB (block0 (unpackF f))
  map_add' x y := by
    repeat' apply Prod.ext
    all_goals simp [packB,pack7,block0,unpackF,unpack7,Vec7.add] <;> ring
  map_smul' a x := by
    repeat' apply Prod.ext
    all_goals simp [packB,pack7,block0,unpackF,unpack7,Vec7.add,smul_eq_mul] <;> ring

def markRot (r : ℝ) : Obs →ₗ[ℝ] BlockCoords where
  toFun f := packB (blockRot r (unpackF f))
  map_add' x y := by
    repeat' apply Prod.ext
    all_goals simp [packB,pack7,blockRot,unpackF,unpack7,
      Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  map_smul' a x := by
    repeat' apply Prod.ext
    all_goals simp [packB,pack7,blockRot,unpackF,unpack7,
      Vec7.add,Vec7.sub,Vec7.scale,smul_eq_mul] <;> ring

def mark1 := markRot rho
def mark2 := markRot (-rho)
def marked : Obs →ₗ[ℝ] TripleCoords := mark0.prod (mark1.prod mark2)
def marked01 : Obs →ₗ[ℝ] PairCoords := mark0.prod mark1
def marked12 : Obs →ₗ[ℝ] PairCoords := mark1.prod mark2
def marked20 : Obs →ₗ[ℝ] PairCoords := mark2.prod mark0

@[simp] theorem mark0_apply (s : State) : mark0 (packF (fourier s))=packB (h0 s) := by
  change packB (block0 (unpackF (packF (fourier s))))=_
  rw [unpack_packF] <;> rfl
@[simp] theorem mark1_apply (s : State) : mark1 (packF (fourier s))=packB (h1 s) := by
  change packB (blockRot rho (unpackF (packF (fourier s))))=_
  rw [unpack_packF] <;> rfl
@[simp] theorem mark2_apply (s : State) : mark2 (packF (fourier s))=packB (h2 s) := by
  change packB (blockRot (-rho) (unpackF (packF (fourier s))))=_
  rw [unpack_packF] <;> rfl

theorem marked_eq (s : State) : marked (packF (fourier s)) =
    (packB (h0 s),packB (h1 s),packB (h2 s)) := by
  simp [marked,LinearMap.prod_apply]
theorem marked01_eq (s : State) : marked01 (packF (fourier s)) =
    (packB (h0 s),packB (h1 s)) := by simp [marked01,LinearMap.prod_apply]
theorem marked12_eq (s : State) : marked12 (packF (fourier s)) =
    (packB (h1 s),packB (h2 s)) := by simp [marked12,LinearMap.prod_apply]
theorem marked20_eq (s : State) : marked20 (packF (fourier s)) =
    (packB (h2 s),packB (h0 s)) := by simp [marked20,LinearMap.prod_apply]

theorem marked_fibers (s t : State) :
    marked (packF (fourier s))=marked (packF (fourier t)) ↔ SameTriple s t := by
  rw [marked_eq,marked_eq]
  simp only [Prod.mk.injEq,packB_injective.eq_iff,SameTriple]
theorem marked01_fibers (s t : State) :
    marked01 (packF (fourier s))=marked01 (packF (fourier t)) ↔ SameTriple s t := by
  rw [marked01_eq,marked01_eq]
  simpa only [Prod.mk.injEq,packB_injective.eq_iff] using pair01_complete s t
theorem marked12_fibers (s t : State) :
    marked12 (packF (fourier s))=marked12 (packF (fourier t)) ↔ SameTriple s t := by
  rw [marked12_eq,marked12_eq]
  simpa only [Prod.mk.injEq,packB_injective.eq_iff] using pair12_complete s t
theorem marked20_fibers (s t : State) :
    marked20 (packF (fourier s))=marked20 (packF (fourier t)) ↔ SameTriple s t := by
  rw [marked20_eq,marked20_eq]
  simpa only [Prod.mk.injEq,packB_injective.eq_iff] using pair20_complete s t

theorem pack_difference (f g : Fourier) :
    packF (difference f g)=packF f-packF g := rfl
theorem pack_scale (a : ℝ) (f : Fourier) :
    packF (scaleFourier a f)=a • packF f := rfl

theorem polarized_coordinates (s : State) (x : Ambient) :
    packF (fourier (plus s (unpack16 x)))-packF (fourier (minus s (unpack16 x)))=
      (2:ℝ) • jac s x := by
  rw [← pack_difference,polar_identity,pack_scale]
  rfl

/-- For any linear readout with the same global fibers, polarization
identifies its differential kernel with the full Fourier kernel. -/
theorem readout_zero_iff {P : Type*} [AddCommGroup P] [Module ℝ P]
    (L : Obs →ₗ[ℝ] P)
    (hL : ∀ a b : State, L (packF (fourier a))=L (packF (fourier b)) ↔ SameTriple a b)
    (s : State) (x : Ambient) : L (jac s x)=0 ↔ jac s x=0 := by
  have hp := congrArg L (polarized_coordinates s x)
  rw [map_sub,map_smul] at hp
  have he :
      L (packF (fourier (plus s (unpack16 x)))) =
        L (packF (fourier (minus s (unpack16 x)))) ↔ L (jac s x)=0 := by
    rw [← sub_eq_zero,hp,smul_eq_zero]
    norm_num
  exact he.symm.trans ((hL _ _).trans ((null_iff_triple s (unpack16 x)).symm.trans (jac_zero s x).symm))

theorem readout_rank_eq {P : Type*} [AddCommGroup P] [Module ℝ P]
    (L : Obs →ₗ[ℝ] P)
    (hL : ∀ a b : State, L (packF (fourier a))=L (packF (fourier b)) ↔ SameTriple a b)
    (s : State) :
    finrank ℝ (LinearMap.range (L.comp (tangentJac s))) =
      finrank ℝ (LinearMap.range (tangentJac s)) := by
  have hk : LinearMap.ker (L.comp (tangentJac s))=LinearMap.ker (tangentJac s) := by
    ext x
    simp only [LinearMap.mem_ker,LinearMap.comp_apply]
    exact readout_zero_iff L hL s x.1
  have h1 := (LinearMap.ker (L.comp (tangentJac s))).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker (tangentJac s)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (L.comp (tangentJac s)).quotKerEquivRange,hk] at h1
  rw [LinearEquiv.finrank_eq (tangentJac s).quotKerEquivRange] at h2
  omega

/-- The actual observation function obtained by composing a marked readout
with the homogeneous Fourier coordinates. -/
def observe {P : Type*} [AddCommGroup P] [Module ℝ P]
    (L : Obs →ₗ[ℝ] P) (x : Ambient) : P := L (fourierMap x)

theorem hasFDerivAt_observe {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : Obs →ₗ[ℝ] P) (x : Ambient) :
    HasFDerivAt (observe L) ((LinearMap.toContinuousLinearMap L).comp (bil x)) x :=
  ((LinearMap.toContinuousLinearMap L).hasFDerivAt (x := fourierMap x)).comp x (hasFDerivAt_fourier x)

/-- Restriction of the actual ambient Fréchet derivative to the source
sphere's tangent hyperplane at the given unit source. -/
def tangentDerivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : Obs →ₗ[ℝ] P) (s : State) : tangent s →ₗ[ℝ] P :=
  (fderiv ℝ (observe L) (pack16 s)).toLinearMap.comp (tangent s).subtype

theorem tangentDerivative_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : Obs →ₗ[ℝ] P) (s : State) :
    tangentDerivative L s = L.comp (tangentJac s) := by
  unfold tangentDerivative
  rw [(hasFDerivAt_observe L (pack16 s)).fderiv]
  apply LinearMap.ext
  intro x
  change L (bil (pack16 s) x.1)=L (jac s x.1)
  rw [bil_apply,unpack_pack16]

/-- The source norm derivative is twice the tangent linear functional. -/
def normSqMap (x : Ambient) : ℝ := sourceSq (unpack16 x)
def normBilinear : Ambient →ₗ[ℝ] (Ambient →ₗ[ℝ] ℝ) where
  toFun x := tangentLin (unpack16 x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [tangentLin,innerState,unpack16,unpack7,Vec7.dot] <;> ring
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp [tangentLin,innerState,unpack16,unpack7,Vec7.dot,smul_eq_mul] <;> ring

def normB : Ambient →L[ℝ] (Ambient →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Ambient →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Ambient →L[ℝ] ℝ)).toLinearMap.comp normBilinear)

theorem normB_apply (x y : Ambient) : normB x y=tangentLin (unpack16 x) y := rfl

theorem hasFDerivAt_normSq (x : Ambient) :
    HasFDerivAt normSqMap ((2:ℝ) • normB x) x := by
  have hf : normSqMap = (fun y : Ambient => normB y y) := by
    funext y
    rw [normB_apply]
    simp [tangentLin,normSqMap,sourceSq,A,innerState,Vec7.dot_self] <;> ring
  rw [hf]
  have h := (normB.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  change normB x y + normB y x = 2 * normB x y
  rw [normB_apply,normB_apply]
  simp [tangentLin,innerState,Vec7.dot] <;> ring

theorem tangent_eq_norm_kernel (s : State) :
    tangent s = LinearMap.ker ((fderiv ℝ normSqMap (pack16 s)).toLinearMap) := by
  rw [(hasFDerivAt_normSq (pack16 s)).fderiv]
  ext x
  simp only [tangent,LinearMap.mem_ker]
  change tangentLin s x=0 ↔ 2 * normB (pack16 s) x=0
  rw [normB_apply,unpack_pack16,mul_eq_zero]
  norm_num

theorem tangentDerivative_rank_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : Obs →ₗ[ℝ] P)
    (hL : ∀ a b : State, L (packF (fourier a))=L (packF (fourier b)) ↔ SameTriple a b)
    (s : State) :
    finrank ℝ (LinearMap.range (tangentDerivative L s))=
      finrank ℝ (LinearMap.range (tangentJac s)) := by
  rw [tangentDerivative_eq]
  exact readout_rank_eq L hL s

def rankF (s : State) : ℕ := finrank ℝ (LinearMap.range (tangentDerivative marked s))
def rank01 (s : State) : ℕ := finrank ℝ (LinearMap.range (tangentDerivative marked01 s))
def rank12 (s : State) : ℕ := finrank ℝ (LinearMap.range (tangentDerivative marked12 s))
def rank20 (s : State) : ℕ := finrank ℝ (LinearMap.range (tangentDerivative marked20 s))

theorem rank_pairs (s : State) :
    rank01 s=rankF s ∧ rank12 s=rankF s ∧ rank20 s=rankF s := by
  unfold rank01 rank12 rank20 rankF
  rw [tangentDerivative_rank_eq marked marked_fibers,
    tangentDerivative_rank_eq marked01 marked01_fibers,
    tangentDerivative_rank_eq marked12 marked12_fibers,
    tangentDerivative_rank_eq marked20 marked20_fibers]
  exact ⟨rfl,rfl,rfl⟩

theorem rankF_regular (s : State) (hs : IsUnitSource s) (hA : 0<A s) :
    rankF s=15 := by
  unfold rankF
  rw [tangentDerivative_rank_eq marked marked_fibers]
  exact regular_rank s hs hA

theorem rankF_noncollinear (s : State) (hs : IsUnitSource s) (hA : A s=0)
    (hw : Vec7.cross s.u s.v≠Vec7.zero) : rankF s=10 := by
  unfold rankF
  rw [tangentDerivative_rank_eq marked marked_fibers]
  exact noncollinear_rank s hs hA hw

theorem rankF_collinear (s : State) (hs : IsUnitSource s) (hA : A s=0)
    (hw : Vec7.cross s.u s.v=Vec7.zero) : rankF s=9 := by
  unfold rankF
  rw [tangentDerivative_rank_eq marked marked_fibers]
  exact collinear_rank s hs hA hw

end
end AnalyticDerivative
end SedenionicHopf
