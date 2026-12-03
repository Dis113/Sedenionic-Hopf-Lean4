import SedenionicHopf.DirectionalKernel

/-!
# Rank of the linearized Fourier observations

Explicit coordinate vector spaces, the actual linear first variation,
and rank-nullity on its tangent restriction. No dimension of a singular
kernel is assumed: the kernel is identified with a hyperplane or an
intersection of two independent hyperplanes in the imaginary octonions.
-/
namespace SedenionicHopf
namespace JacobianRank
open DirectionalKernel
open Module Submodule
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev V7 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Ambient := ℝ × ℝ × V7 × V7
abbrev Obs := ℝ × ℝ × ℝ × ℝ × V7 × V7 × V7

def pack7 (u : Vec7) : V7 := (u.x1,u.x2,u.x3,u.x4,u.x5,u.x6,u.x7)
def unpack7 (x : V7) : Vec7 :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩
def pack16 (s : State) : Ambient := (s.a,s.b,pack7 s.u,pack7 s.v)
def unpack16 (x : Ambient) : State := ⟨x.1,x.2.1,unpack7 x.2.2.1,unpack7 x.2.2.2⟩
def packF (f : Fourier) : Obs := (f.c,f.t,f.d,f.xi,pack7 f.z,pack7 f.p,pack7 f.q)
def unpackF (x : Obs) : Fourier :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,unpack7 x.2.2.2.2.1,
    unpack7 x.2.2.2.2.2.1,unpack7 x.2.2.2.2.2.2⟩

@[simp] theorem unpack_pack7 (u : Vec7) : unpack7 (pack7 u)=u := by cases u; rfl
@[simp] theorem pack_unpack7 (x : V7) : pack7 (unpack7 x)=x := rfl
@[simp] theorem unpack_pack16 (s : State) : unpack16 (pack16 s)=s := by cases s; rfl
@[simp] theorem pack_unpack16 (x : Ambient) : pack16 (unpack16 x)=x := rfl
@[simp] theorem unpack_packF (f : Fourier) : unpackF (packF f)=f := by cases f; rfl
@[simp] theorem pack_unpackF (x : Obs) : packF (unpackF x)=x := rfl
@[simp] theorem packF_zero : packF zeroFourier=0 := rfl
@[simp] theorem unpackF_zero : unpackF 0=zeroFourier := rfl
@[simp] theorem pack16_zero : pack16 zeroState=0 := rfl
@[simp] theorem unpack16_zero : unpack16 0=zeroState := rfl
@[simp] theorem unpack7_zero : unpack7 0=Vec7.zero := rfl

theorem packF_zero_iff (f : Fourier) : packF f=0 ↔ f=zeroFourier := by
  constructor
  · intro h
    simpa using congrArg unpackF h
  · rintro rfl; exact packF_zero

theorem unpack16_zero_iff (x : Ambient) : unpack16 x=zeroState ↔ x=0 := by
  constructor
  · intro h; simpa using congrArg pack16 h
  · rintro rfl; exact unpack16_zero

theorem dim7 : finrank ℝ V7=7 := by norm_num [V7, Module.finrank_prod]
theorem dim16 : finrank ℝ Ambient=16 := by norm_num [Ambient,V7,Module.finrank_prod]
theorem dim2 : finrank ℝ (ℝ × ℝ)=2 := by norm_num [Module.finrank_prod]

/-- Linear map given by the exact first-order terms, not by an assumed rank. -/
def jac (s : State) : Ambient →ₗ[ℝ] Obs where
  toFun x := packF (variation s (unpack16 x))
  map_add' x y := by
    repeat' apply Prod.ext
    all_goals simp [packF,pack7,variation,unpack16,unpack7,Vec7.dot,Vec7.cross,
      Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  map_smul' a x := by
    repeat' apply Prod.ext
    all_goals simp [packF,pack7,variation,unpack16,unpack7,Vec7.dot,Vec7.cross,
      Vec7.add,Vec7.sub,Vec7.scale,smul_eq_mul] <;> ring

theorem jac_zero (s : State) (x : Ambient) : jac s x=0 ↔ Null s (unpack16 x) :=
  packF_zero_iff _

def tangentLin (s : State) : Ambient →ₗ[ℝ] ℝ where
  toFun x := innerState s (unpack16 x)
  map_add' x y := by simp [innerState,unpack16,unpack7,Vec7.dot] <;> ring
  map_smul' a x := by simp [innerState,unpack16,unpack7,Vec7.dot,smul_eq_mul] <;> ring

def tangent (s : State) : Submodule ℝ Ambient := LinearMap.ker (tangentLin s)
def tangentJac (s : State) : tangent s →ₗ[ℝ] Obs := (jac s).comp (tangent s).subtype

private theorem dot_comm (u v : Vec7) : Vec7.dot u v=Vec7.dot v u := by
  simp only [Vec7.dot]; ring
private theorem dot_add (u x y : Vec7) :
    Vec7.dot u (Vec7.add x y)=Vec7.dot u x+Vec7.dot u y := by
  simp only [Vec7.dot,Vec7.add]; ring

def dotLin (u : Vec7) : V7 →ₗ[ℝ] ℝ where
  toFun x := Vec7.dot u (unpack7 x)
  map_add' x y := by simp [Vec7.dot,unpack7] <;> ring
  map_smul' a x := by simp [Vec7.dot,unpack7,smul_eq_mul] <;> ring

def constraint (u w : Vec7) : V7 →ₗ[ℝ] ℝ × ℝ := (dotLin u).prod (dotLin w)

theorem dotLin_surj (u : Vec7) (hu : Vec7.sq u≠0) : Function.Surjective (dotLin u) := by
  intro r
  refine ⟨pack7 (Vec7.scale (r/Vec7.sq u) u), ?_⟩
  change Vec7.dot u (Vec7.scale (r/Vec7.sq u) u)=r
  rw [Vec7.dot_scale_right,Vec7.dot_self]
  field_simp [hu]

/-- The two orthogonal, nonzero constraint vectors really impose two
independent real equations. -/
theorem constraint_surj (u w : Vec7) (hu : Vec7.sq u≠0) (hw : Vec7.sq w≠0)
    (ho : Vec7.dot u w=0) : Function.Surjective (constraint u w) := by
  intro r
  refine ⟨pack7 (Vec7.add (Vec7.scale (r.1/Vec7.sq u) u)
    (Vec7.scale (r.2/Vec7.sq w) w)), ?_⟩
  have ho' : Vec7.dot w u=0 := (dot_comm w u).trans ho
  apply Prod.ext
  · change Vec7.dot u (Vec7.add (Vec7.scale (r.1/Vec7.sq u) u)
        (Vec7.scale (r.2/Vec7.sq w) w))=r.1
    rw [dot_add,Vec7.dot_scale_right,Vec7.dot_scale_right,Vec7.dot_self,ho]
    field_simp [hu,hw]
  · change Vec7.dot w (Vec7.add (Vec7.scale (r.1/Vec7.sq u) u)
        (Vec7.scale (r.2/Vec7.sq w) w))=r.2
    rw [dot_add,Vec7.dot_scale_right,Vec7.dot_scale_right,Vec7.dot_self,ho']
    field_simp [hu,hw]

private theorem constraint_zero (u : Vec7) :
    LinearMap.ker (constraint u Vec7.zero)=LinearMap.ker (dotLin u) := by
  ext x
  simp only [LinearMap.mem_ker]
  change (Vec7.dot u (unpack7 x),Vec7.dot Vec7.zero (unpack7 x))=0 ↔
    Vec7.dot u (unpack7 x)=0
  rw [Vec7.dot_zero_left]
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h; exact Prod.ext h rfl

def graphLin (s : State) : V7 →ₗ[ℝ] V7 where
  toFun x := pack7 (graph s.u s.v (unpack7 x))
  map_add' x y := by
    repeat' apply Prod.ext
    all_goals simp [pack7,graph,unpack7,Vec7.cross,Vec7.scale,Vec7.sub] <;> ring
  map_smul' a x := by
    repeat' apply Prod.ext
    all_goals simp [pack7,graph,unpack7,Vec7.cross,Vec7.scale,Vec7.sub,smul_eq_mul] <;> ring

def graphEmbed (s : State) : V7 →ₗ[ℝ] Ambient where
  toFun x := (0,0,x,graphLin s x)
  map_add' x y := by simp
  map_smul' a x := by simp

def endpointEmbed : V7 →ₗ[ℝ] Ambient where
  toFun x := (0,0,0,x)
  map_add' x y := by simp
  map_smul' a x := by simp

theorem graphEmbed_inj (s : State) : Function.Injective (graphEmbed s) := by
  intro x y h
  exact congrArg (fun a : Ambient => a.2.2.1) h
theorem endpointEmbed_inj : Function.Injective endpointEmbed := by
  intro x y h
  exact congrArg (fun a : Ambient => a.2.2.2) h

/-- Kernel equivalence induced by an injective linear parameterization
which covers every point of the target kernel. -/
private def kernelEquiv {V W X Y : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : V →ₗ[ℝ] W) (g : X →ₗ[ℝ] Y) (e : V →ₗ[ℝ] X)
    (he : Function.Injective e)
    (hcompat : ∀ x, f x=0 ↔ g (e x)=0)
    (hcover : ∀ x, g x=0 → ∃ y, e y=x) :
    LinearMap.ker f ≃ₗ[ℝ] LinearMap.ker g := by
  let L : LinearMap.ker f →ₗ[ℝ] LinearMap.ker g :=
    { toFun := fun x => ⟨e x.1, LinearMap.mem_ker.mpr ((hcompat x.1).mp
          (LinearMap.mem_ker.mp x.2))⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add e x.1 y.1
      map_smul' := by intro a x; apply Subtype.ext; exact map_smul e a x.1 }
  apply LinearEquiv.ofBijective L
  constructor
  · intro x y h
    apply Subtype.ext
    exact he (congrArg Subtype.val h)
  · intro x
    obtain ⟨y,hy⟩ := hcover x.1 (LinearMap.mem_ker.mp x.2)
    have h : g (e y)=0 := by rw [hy]; exact LinearMap.mem_ker.mp x.2
    refine ⟨⟨y,LinearMap.mem_ker.mpr ((hcompat y).mpr h)⟩,?_⟩
    apply Subtype.ext
    exact hy

theorem graph_kernel_compat (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hr : Vec7.sq s.u≠0) (x : V7) :
    constraint s.u (Vec7.cross s.u s.v) x=0 ↔ jac s (graphEmbed s x)=0 := by
  have hk := (jac_zero s (graphEmbed s x)).trans
    (critical_graph_null s (unpack16 (graphEmbed s x)) hs hA hr)
  change jac s (graphEmbed s x)=0 ↔
    ((0:ℝ)=0 ∧ (0:ℝ)=0 ∧ Vec7.dot s.u (unpack7 x)=0 ∧
      Vec7.dot (unpack7 x) (Vec7.cross s.u s.v)=0 ∧
      graph s.u s.v (unpack7 x)=graph s.u s.v (unpack7 x)) at hk
  change (Vec7.dot s.u (unpack7 x),Vec7.dot (Vec7.cross s.u s.v) (unpack7 x))=0 ↔ _
  constructor
  · intro h
    exact hk.mpr ⟨rfl,rfl,congrArg Prod.fst h,
      (dot_comm _ _).trans (congrArg Prod.snd h),rfl⟩
  · intro h
    obtain ⟨_,_,h1,h2,_⟩ := hk.mp h
    exact Prod.ext h1 ((dot_comm _ _).trans h2)

theorem graph_kernel_cover (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hr : Vec7.sq s.u≠0) (x : Ambient) (hx : jac s x=0) :
    ∃ y, graphEmbed s y=x := by
  obtain ⟨ha,hb,_,_,hv⟩ := (critical_graph_null s (unpack16 x) hs hA hr).mp
    ((jac_zero s x).mp hx)
  refine ⟨pack7 (unpack16 x).u,?_⟩
  have he : (⟨0,0,(unpack16 x).u,graph s.u s.v (unpack16 x).u⟩ : State)=unpack16 x :=
    State.ext ha.symm hb.symm rfl hv.symm
  change pack16 (⟨0,0,(unpack16 x).u,graph s.u s.v (unpack16 x).u⟩ : State)=x
  rw [he,pack_unpack16]

theorem endpoint_kernel_compat (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hu : s.u=Vec7.zero) (x : V7) :
    dotLin s.v x=0 ↔ jac s (endpointEmbed x)=0 := by
  have hk := (jac_zero s (endpointEmbed x)).trans
    (critical_endpoint_null s (unpack16 (endpointEmbed x)) hs hA hu)
  change jac s (endpointEmbed x)=0 ↔
    ((0:ℝ)=0 ∧ (0:ℝ)=0 ∧ Vec7.zero=Vec7.zero ∧ Vec7.dot s.v (unpack7 x)=0) at hk
  change Vec7.dot s.v (unpack7 x)=0 ↔ _
  simpa using hk.symm

theorem endpoint_kernel_cover (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hu : s.u=Vec7.zero) (x : Ambient) (hx : jac s x=0) :
    ∃ y, endpointEmbed y=x := by
  obtain ⟨ha,hb,hx',_⟩ := (critical_endpoint_null s (unpack16 x) hs hA hu).mp
    ((jac_zero s x).mp hx)
  refine ⟨pack7 (unpack16 x).v,?_⟩
  have he : (⟨0,0,Vec7.zero,(unpack16 x).v⟩ : State)=unpack16 x :=
    State.ext ha.symm hb.symm hx'.symm rfl
  change pack16 (⟨0,0,Vec7.zero,(unpack16 x).v⟩ : State)=x
  rw [he,pack_unpack16]

private theorem rank_nullity {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) :
    finrank ℝ (LinearMap.range f)+finrank ℝ (LinearMap.ker f)=finrank ℝ V := by
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at h
  exact h

private theorem dimker_surj {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W)
    (h : Function.Surjective f) :
    finrank ℝ (LinearMap.ker f)=finrank ℝ V-finrank ℝ W := by
  have hh := rank_nullity f
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at hh
  omega

theorem regular_kernel_dim (s : State) (hA : 0<A s) :
    finrank ℝ (LinearMap.ker (jac s))=0 := by
  have hk : LinearMap.ker (jac s)=⊥ := by
    ext x
    rw [LinearMap.mem_ker,jac_zero,regular_null s _ hA,unpack16_zero_iff,Submodule.mem_bot]
  rw [hk]
  simp

theorem critical_noncollinear_kernel_dim (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    finrank ℝ (LinearMap.ker (jac s))=5 := by
  have hu : Vec7.sq s.u≠0 := by
    intro h
    exact hw (by rw [Vec7.sq_eq_zero h,Vec7.cross_zero_left])
  have hw' : Vec7.sq (Vec7.cross s.u s.v)≠0 := fun h => hw (Vec7.sq_eq_zero h)
  let e := kernelEquiv (constraint s.u (Vec7.cross s.u s.v)) (jac s) (graphEmbed s)
    (graphEmbed_inj s) (graph_kernel_compat s hs hA hu) (graph_kernel_cover s hs hA hu)
  rw [← LinearEquiv.finrank_eq e,
    dimker_surj _ (constraint_surj s.u _ hu hw' (Vec7.dot_cross_left s.u s.v)),dim7,dim2]

theorem critical_collinear_kernel_dim (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    finrank ℝ (LinearMap.ker (jac s))=6 := by
  by_cases hu : Vec7.sq s.u=0
  · have hu' := Vec7.sq_eq_zero hu
    have hv : Vec7.sq s.v≠0 := by
      change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
      rw [hA,hu] at hs
      intro h; rw [h] at hs; norm_num at hs
    let e := kernelEquiv (dotLin s.v) (jac s) endpointEmbed endpointEmbed_inj
      (endpoint_kernel_compat s hs hA hu') (endpoint_kernel_cover s hs hA hu')
    rw [← LinearEquiv.finrank_eq e,dimker_surj _ (dotLin_surj _ hv),dim7]
    norm_num
  · let e := kernelEquiv (constraint s.u (Vec7.cross s.u s.v)) (jac s) (graphEmbed s)
      (graphEmbed_inj s) (graph_kernel_compat s hs hA hu) (graph_kernel_cover s hs hA hu)
    rw [← LinearEquiv.finrank_eq e,hw,constraint_zero,dimker_surj _ (dotLin_surj _ hu),dim7]
    norm_num

theorem tangent_dim (s : State) (hs : IsUnitSource s) : finrank ℝ (tangent s)=15 := by
  have hself : innerState s s=1 := by
    change sourceSq s=1 at hs
    rw [← hs]
    simp only [innerState,sourceSq,A,Vec7.dot_self]
    ring
  have hsurj : Function.Surjective (tangentLin s) := by
    intro r
    refine ⟨r • pack16 s,?_⟩
    rw [map_smul]
    change r*innerState s s=r
    rw [hself,mul_one]
  rw [tangent,dimker_surj _ hsurj,dim16]
  norm_num

theorem tangent_kernel_dim (s : State) :
    finrank ℝ (LinearMap.ker (tangentJac s))=finrank ℝ (LinearMap.ker (jac s)) := by
  have hle : LinearMap.ker (jac s) ≤ tangent s := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact null_tangent s (unpack16 x) ((jac_zero s x).mp (LinearMap.mem_ker.mp hx))
  have hk : LinearMap.ker (tangentJac s)=(LinearMap.ker (jac s)).comap (tangent s).subtype := rfl
  rw [hk,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)]

/-- Rank 15 of the first variation on the tangent space at a regular point. -/
theorem regular_rank (s : State) (hs : IsUnitSource s) (hA : 0<A s) :
    finrank ℝ (LinearMap.range (tangentJac s))=15 := by
  have h := rank_nullity (tangentJac s)
  rw [tangent_dim s hs,tangent_kernel_dim,regular_kernel_dim s hA] at h
  omega

/-- Rank 10 on the noncollinear critical stratum. -/
theorem noncollinear_rank (s : State) (hs : IsUnitSource s) (hA : A s=0)
    (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    finrank ℝ (LinearMap.range (tangentJac s))=10 := by
  have h := rank_nullity (tangentJac s)
  rw [tangent_dim s hs,tangent_kernel_dim,critical_noncollinear_kernel_dim s hs hA hw] at h
  omega

/-- Rank 9 on the collinear critical stratum, including either endpoint. -/
theorem collinear_rank (s : State) (hs : IsUnitSource s) (hA : A s=0)
    (hw : Vec7.cross s.u s.v=Vec7.zero) :
    finrank ℝ (LinearMap.range (tangentJac s))=9 := by
  have h := rank_nullity (tangentJac s)
  rw [tangent_dim s hs,tangent_kernel_dim,critical_collinear_kernel_dim s hs hA hw] at h
  omega

end
end JacobianRank
end SedenionicHopf
