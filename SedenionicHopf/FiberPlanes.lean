import SedenionicHopf.JacobianRank

/-!
# Singular fibers as the entire unit spheres of linear subspaces

The source uses the real sum-of-squares norm of the sixteen coordinates,
rather than the product norm on the implementation type. We construct
the six- and seven-dimensional linear subspaces explicitly and prove
equality of their whole unit spheres with the joint measurement fibers.
This is the linear-subspace assertion of Theorem 3.1; the homeomorphisms
of the sign quotients with projective spaces are separate obligations.
-/
namespace SedenionicHopf
namespace FiberPlanes
open JacobianRank
open Module
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def fiber (s : State) : Set Ambient :=
  {x | IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x)}

def unitIn (W : Submodule ℝ Ambient) : Set Ambient :=
  {x | x ∈ W ∧ IsUnitSource (unpack16 x)}

def graphDomain (s : State) : Submodule ℝ V7 :=
  LinearMap.ker (dotLin (Vec7.cross s.u s.v))

def graphInclusion (s : State) : graphDomain s →ₗ[ℝ] Ambient :=
  (graphEmbed s).comp (graphDomain s).subtype

def graphPlane (s : State) : Submodule ℝ Ambient :=
  LinearMap.range (graphInclusion s)

def endpointPlane : Submodule ℝ Ambient := LinearMap.range endpointEmbed

theorem mem_graphPlane (s : State) (x : Ambient) :
    x ∈ graphPlane s ↔
      (unpack16 x).a=0 ∧ (unpack16 x).b=0 ∧
      Vec7.dot (unpack16 x).u (Vec7.cross s.u s.v)=0 ∧
      (unpack16 x).v=graph s.u s.v (unpack16 x).u := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
    have hz := LinearMap.mem_ker.mp y.2
    change Vec7.dot (Vec7.cross s.u s.v) (unpack7 y.1)=0 at hz
    change graphEmbed s y.1=x at hy
    rw [← hy]
    change (0:ℝ)=0 ∧ (0:ℝ)=0 ∧
      Vec7.dot (unpack7 y.1) (Vec7.cross s.u s.v)=0 ∧
      unpack7 (pack7 (graph s.u s.v (unpack7 y.1)))=graph s.u s.v (unpack7 y.1)
    refine ⟨rfl,rfl,?_,unpack_pack7 _⟩
    simp only [Vec7.dot] at hz ⊢
    linear_combination hz
  · rintro ⟨ha,hb,ho,hv⟩
    let u : V7 := pack7 (unpack16 x).u
    have hu : u ∈ graphDomain s := by
      apply LinearMap.mem_ker.mpr
      change Vec7.dot (Vec7.cross s.u s.v) (unpack7 u)=0
      rw [show unpack7 u=(unpack16 x).u by simp [u]]
      simp only [Vec7.dot] at ho ⊢
      linear_combination ho
    apply LinearMap.mem_range.mpr
    refine ⟨⟨u,hu⟩,?_⟩
    have he : (⟨0,0,(unpack16 x).u,graph s.u s.v (unpack16 x).u⟩ : State)=unpack16 x :=
      State.ext ha.symm hb.symm rfl hv.symm
    change graphEmbed s u=x
    change (0,0,u,graphLin s u)=x
    change pack16 (⟨0,0,(unpack16 x).u,graph s.u s.v (unpack7 u)⟩ : State)=x
    rw [show unpack7 u=(unpack16 x).u by simp [u],he,pack_unpack16]

theorem mem_endpointPlane (x : Ambient) :
    x ∈ endpointPlane ↔
      (unpack16 x).a=0 ∧ (unpack16 x).b=0 ∧ (unpack16 x).u=Vec7.zero := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
    rw [← hy]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨ha,hb,hu⟩
    apply LinearMap.mem_range.mpr
    refine ⟨pack7 (unpack16 x).v,?_⟩
    have he : (⟨0,0,Vec7.zero,(unpack16 x).v⟩ : State)=unpack16 x :=
      State.ext ha.symm hb.symm hu.symm rfl
    change pack16 (⟨0,0,Vec7.zero,(unpack16 x).v⟩ : State)=x
    rw [he,pack_unpack16]

theorem graphPlane_dim (s : State) :
    finrank ℝ (graphPlane s)=finrank ℝ (graphDomain s) := by
  have hi : Function.Injective (graphInclusion s) := by
    intro x y h
    apply Subtype.ext
    exact graphEmbed_inj s h
  exact LinearMap.finrank_range_of_inj hi

theorem graphPlane_dim_noncollinear (s : State) (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    finrank ℝ (graphPlane s)=6 := by
  have hw' : Vec7.sq (Vec7.cross s.u s.v)≠0 := fun h => hw (Vec7.sq_eq_zero h)
  let L := dotLin (Vec7.cross s.u s.v)
  have h := (LinearMap.ker L).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq L.quotKerEquivRange,LinearMap.range_eq_top.mpr (dotLin_surj _ hw'),
      finrank_top,dim7] at h
  change finrank ℝ ℝ + finrank ℝ (graphDomain s)=7 at h
  have h1 : finrank ℝ ℝ=1 := by simp
  rw [h1] at h
  rw [graphPlane_dim]
  omega

theorem graphPlane_dim_collinear (s : State) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    finrank ℝ (graphPlane s)=7 := by
  rw [graphPlane_dim]
  have h : graphDomain s=⊤ := by
    ext x
    simp only [graphDomain,LinearMap.mem_ker,Submodule.mem_top]
    change Vec7.dot (Vec7.cross s.u s.v) (unpack7 x)=0 ↔ True
    rw [hw,Vec7.dot_zero_left]
    simp
  rw [h,finrank_top,dim7]

theorem endpointPlane_dim : finrank ℝ endpointPlane=7 := by
  unfold endpointPlane
  rw [LinearMap.finrank_range_of_inj endpointEmbed_inj,dim7]

/-- Every point of the graph plane with the prescribed total unit norm
has exactly the same Gram data as the target, and conversely. -/
theorem graph_fiber_eq (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hr : Vec7.sq s.u≠0) :
    fiber s=unitIn (graphPlane s) := by
  ext x
  change (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x)) ↔
    (x ∈ graphPlane s ∧ IsUnitSource (unpack16 x))
  constructor
  · rintro ⟨hx,hF⟩
    obtain ⟨ha,hb,hg⟩ := (critical_fiber s (unpack16 x) hs hx hA).mp hF
    obtain ⟨_,ho,hv⟩ := (gram_fiber_graph s.u s.v (unpack16 x).u (unpack16 x).v hr).mp hg
    exact ⟨(mem_graphPlane s x).mpr ⟨ha,hb,ho,hv⟩,hx⟩
  · rintro ⟨hp,hx⟩
    obtain ⟨ha,hb,ho,hv⟩ := (mem_graphPlane s x).mp hp
    let t := unpack16 x
    change t.a=0 at ha
    change t.b=0 at hb
    change Vec7.dot t.u (Vec7.cross s.u s.v)=0 at ho
    change t.v=graph s.u s.v t.u at hv
    have ht : A t=0 := by simp [A,ha,hb]
    have hsn : Vec7.sq s.u+Vec7.sq s.v=1 := by
      change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
      linarith
    have htn : Vec7.sq t.u+Vec7.sq t.v=1 := by
      change A t+Vec7.sq t.u+Vec7.sq t.v=1 at hx
      linarith
    have hg := (DirectionalKernel.graph_data s.u s.v t.u hr ho).2.2
    rw [← hv] at hg
    have hvn := (eq_div_iff hr).mp hg
    have h : Vec7.sq t.u*(Vec7.sq s.u+Vec7.sq s.v)=Vec7.sq s.u := by
      linear_combination Vec7.sq s.u*htn-hvn
    rw [hsn,mul_one] at h
    exact ⟨hx,(critical_fiber s t hs hx hA).mpr
      ⟨ha,hb,(gram_fiber_graph s.u s.v t.u t.v hr).mpr ⟨h,ho,hv⟩⟩⟩

theorem endpoint_fiber_eq (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hu : s.u=Vec7.zero) :
    fiber s=unitIn endpointPlane := by
  ext x
  change (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x)) ↔
    (x ∈ endpointPlane ∧ IsUnitSource (unpack16 x))
  constructor
  · rintro ⟨hx,hF⟩
    obtain ⟨ha,hb,hu',_⟩ := (critical_collinear_endpoint s (unpack16 x) hs hx hA hu).mp hF
    exact ⟨(mem_endpointPlane x).mpr ⟨ha,hb,hu'⟩,hx⟩
  · rintro ⟨hp,hx⟩
    obtain ⟨ha,hb,hu'⟩ := (mem_endpointPlane x).mp hp
    have hA' : A (unpack16 x)=0 := by simp [A,ha,hb]
    have hsn : Vec7.sq s.v=1 := by
      change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
      simpa [hA,hu,Vec7.sq_zero] using hs
    have hxn : Vec7.sq (unpack16 x).v=1 := by
      change A (unpack16 x)+Vec7.sq (unpack16 x).u+Vec7.sq (unpack16 x).v=1 at hx
      simpa [hA',hu',Vec7.sq_zero] using hx
    exact ⟨hx,(critical_collinear_endpoint s (unpack16 x) hs hx hA hu).mpr
      ⟨ha,hb,hu',hxn.trans hsn.symm⟩⟩

/-- The noncollinear singular fiber is the entire unit sphere of a
six-dimensional real subspace. -/
theorem noncollinear_unit_plane (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    ∃ W : Submodule ℝ Ambient, finrank ℝ W=6 ∧ fiber s=unitIn W := by
  have hu : Vec7.sq s.u≠0 := by
    intro h
    exact hw (by rw [Vec7.sq_eq_zero h,Vec7.cross_zero_left])
  exact ⟨graphPlane s,graphPlane_dim_noncollinear s hw,graph_fiber_eq s hs hA hu⟩

/-- The collinear singular fiber is the entire unit sphere of a
seven-dimensional real subspace, including the endpoint u=0. -/
theorem collinear_unit_plane (s : State) (hs : IsUnitSource s)
    (hA : A s=0) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    ∃ W : Submodule ℝ Ambient, finrank ℝ W=7 ∧ fiber s=unitIn W := by
  by_cases hu : Vec7.sq s.u=0
  · exact ⟨endpointPlane,endpointPlane_dim,endpoint_fiber_eq s hs hA (Vec7.sq_eq_zero hu)⟩
  · exact ⟨graphPlane s,graphPlane_dim_collinear s hw,graph_fiber_eq s hs hA hu⟩

end
end FiberPlanes
end SedenionicHopf
