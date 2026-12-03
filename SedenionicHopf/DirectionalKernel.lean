import SedenionicHopf.ImageEquations

/-!
# Exact directional kernels of the marked Hopf observations

The explicit first-order Fourier variation is twice the polarization of
the homogeneous quadratic coordinate map. We prove its full zero set for
regular, noncollinear critical, and collinear critical sources. The
analytic differential and finrank calculations are separate tasks.
-/
namespace SedenionicHopf
namespace DirectionalKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def zeroState : State := ⟨0,0,Vec7.zero,Vec7.zero⟩
def zeroFourier : Fourier := ⟨0,0,0,0,Vec7.zero,Vec7.zero,Vec7.zero⟩
def plus (s x : State) : State :=
  ⟨s.a+x.a,s.b+x.b,Vec7.add s.u x.u,Vec7.add s.v x.v⟩
def minus (s x : State) : State :=
  ⟨s.a-x.a,s.b-x.b,Vec7.sub s.u x.u,Vec7.sub s.v x.v⟩
def innerState (s x : State) : ℝ :=
  s.a*x.a+s.b*x.b+Vec7.dot s.u x.u+Vec7.dot s.v x.v

/-- The actual directional linear terms of the seven Fourier quantities. -/
def variation (s x : State) : Fourier :=
  ⟨2*(s.a*x.b+s.b*x.a), 2*(s.a*x.a-s.b*x.b),
   2*(Vec7.dot s.u x.u-Vec7.dot s.v x.v),
   2*(Vec7.dot x.u s.v+Vec7.dot s.u x.v),
   Vec7.scale (-2) (Vec7.add (Vec7.cross x.u s.v) (Vec7.cross s.u x.v)),
   Vec7.scale 2 (Vec7.sub (Vec7.add (Vec7.scale s.b x.u) (Vec7.scale x.b s.u))
     (Vec7.add (Vec7.scale s.a x.v) (Vec7.scale x.a s.v))),
   Vec7.scale 2 (Vec7.add (Vec7.add (Vec7.scale s.a x.u) (Vec7.scale x.a s.u))
     (Vec7.add (Vec7.scale s.b x.v) (Vec7.scale x.b s.v)))⟩

def difference (f g : Fourier) : Fourier :=
  ⟨f.c-g.c,f.t-g.t,f.d-g.d,f.xi-g.xi,
    Vec7.sub f.z g.z,Vec7.sub f.p g.p,Vec7.sub f.q g.q⟩
def scaleFourier (a : ℝ) (f : Fourier) : Fourier :=
  ⟨a*f.c,a*f.t,a*f.d,a*f.xi,Vec7.scale a f.z,Vec7.scale a f.p,Vec7.scale a f.q⟩

def Null (s x : State) : Prop := variation s x=zeroFourier

private theorem scale_zero_vec (a : ℝ) : Vec7.scale a Vec7.zero=Vec7.zero := by
  apply Vec7.ext <;> simp [Vec7.scale,Vec7.zero]

private theorem scale_vec_zero_iff (a : ℝ) (ha : a≠0) (x : Vec7) :
    Vec7.scale a x=Vec7.zero ↔ x=Vec7.zero := by
  constructor
  · intro h
    exact Vec7.scale_inj ha (h.trans (scale_zero_vec a).symm)
  · rintro rfl
    exact scale_zero_vec a

theorem difference_zero (f g : Fourier) :
    difference f g=zeroFourier ↔ f=g := by
  constructor
  · intro h
    exact Fourier.ext
      (sub_eq_zero.mp (congrArg Fourier.c h))
      (sub_eq_zero.mp (congrArg Fourier.t h))
      (sub_eq_zero.mp (congrArg Fourier.d h))
      (sub_eq_zero.mp (congrArg Fourier.xi h))
      (Vec7.sub_eq_zero (congrArg Fourier.z h))
      (Vec7.sub_eq_zero (congrArg Fourier.p h))
      (Vec7.sub_eq_zero (congrArg Fourier.q h))
  · rintro rfl
    apply Fourier.ext
    · simp [difference,zeroFourier]
    · simp [difference,zeroFourier]
    · simp [difference,zeroFourier]
    · simp [difference,zeroFourier]
    · apply Vec7.ext <;> simp [difference,zeroFourier,Vec7.sub,Vec7.zero]
    · apply Vec7.ext <;> simp [difference,zeroFourier,Vec7.sub,Vec7.zero]
    · apply Vec7.ext <;> simp [difference,zeroFourier,Vec7.sub,Vec7.zero]

private theorem scale_fourier_two_zero (f : Fourier) :
    scaleFourier 2 f=zeroFourier ↔ f=zeroFourier := by
  constructor
  · intro h
    apply Fourier.ext
    · have h' := congrArg Fourier.c h
      change 2*f.c=0 at h'
      change f.c=0
      linarith
    · have h' := congrArg Fourier.t h
      change 2*f.t=0 at h'
      change f.t=0
      linarith
    · have h' := congrArg Fourier.d h
      change 2*f.d=0 at h'
      change f.d=0
      linarith
    · have h' := congrArg Fourier.xi h
      change 2*f.xi=0 at h'
      change f.xi=0
      linarith
    · exact (scale_vec_zero_iff 2 (by norm_num) f.z).mp (congrArg Fourier.z h)
    · exact (scale_vec_zero_iff 2 (by norm_num) f.p).mp (congrArg Fourier.p h)
    · exact (scale_vec_zero_iff 2 (by norm_num) f.q).mp (congrArg Fourier.q h)
  · rintro rfl
    apply Fourier.ext
    · norm_num [scaleFourier,zeroFourier]
    · norm_num [scaleFourier,zeroFourier]
    · norm_num [scaleFourier,zeroFourier]
    · norm_num [scaleFourier,zeroFourier]
    · exact scale_zero_vec 2
    · exact scale_zero_vec 2
    · exact scale_zero_vec 2

/-- Exact polarization, not a finite-difference approximation. -/
theorem polar_identity (s x : State) :
    difference (fourier (plus s x)) (fourier (minus s x)) =
      scaleFourier 2 (variation s x) := by
  apply Fourier.ext
  · simp only [difference,fourier,c,plus,minus,scaleFourier,variation]; ring
  · simp only [difference,fourier,t,plus,minus,scaleFourier,variation]; ring
  · simp only [difference,fourier,d,plus,minus,scaleFourier,variation,
      Vec7.sq,Vec7.dot,Vec7.add,Vec7.sub]; ring
  · simp only [difference,fourier,xi,plus,minus,scaleFourier,variation,
      Vec7.dot,Vec7.add,Vec7.sub]; ring
  · apply Vec7.ext <;> simp only [difference,fourier,z,plus,minus,scaleFourier,variation,
      Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [difference,fourier,p,plus,minus,scaleFourier,variation,
      Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [difference,fourier,q,plus,minus,scaleFourier,variation,
      Vec7.add,Vec7.sub,Vec7.scale] <;> ring

theorem null_iff_triple (s x : State) :
    Null s x ↔ SameTriple (plus s x) (minus s x) := by
  rw [Null,← scale_fourier_two_zero,← polar_identity,difference_zero]
  exact ⟨fourier_sameTriple,sameTriple_fourier⟩

theorem null_iff_pair01 (s x : State) :
    Null s x ↔ h0 (plus s x)=h0 (minus s x) ∧ h1 (plus s x)=h1 (minus s x) :=
  (null_iff_triple s x).trans (pair01_complete _ _).symm

theorem null_iff_pair12 (s x : State) :
    Null s x ↔ h1 (plus s x)=h1 (minus s x) ∧ h2 (plus s x)=h2 (minus s x) :=
  (null_iff_triple s x).trans (pair12_complete _ _).symm

theorem null_iff_pair20 (s x : State) :
    Null s x ↔ h2 (plus s x)=h2 (minus s x) ∧ h0 (plus s x)=h0 (minus s x) :=
  (null_iff_triple s x).trans (pair20_complete _ _).symm

private theorem source_nonneg (s : State) : 0≤sourceSq s := by
  unfold sourceSq
  exact add_nonneg (add_nonneg (A_nonneg s) (Vec7.sq_nonneg s.u)) (Vec7.sq_nonneg s.v)

/-- Every zero direction is automatically tangent to the source norm sphere. -/
theorem null_tangent (s x : State) (h : Null s x) : innerState s x=0 := by
  have hh := congrArg blockSq ((null_iff_triple s x).mp h).1
  rw [hopf_norm,hopf_norm] at hh
  have he : (sourceSq (plus s x)-sourceSq (minus s x))*
      (sourceSq (plus s x)+sourceSq (minus s x))=0 := by linear_combination hh
  have hn : sourceSq (plus s x)=sourceSq (minus s x) := by
    rcases mul_eq_zero.mp he with hz | hz
    · exact sub_eq_zero.mp hz
    · linarith [source_nonneg (plus s x),source_nonneg (minus s x)]
  simp only [sourceSq,A,plus,minus,Vec7.sq,Vec7.add,Vec7.sub,innerState,Vec7.dot] at hn ⊢
  linear_combination hn/4

private theorem null_zero (s : State) : Null s zeroState := by
  apply (null_iff_triple s zeroState).mpr
  have h : plus s zeroState=minus s zeroState := by
    apply State.ext
    · simp [plus,minus,zeroState]
    · simp [plus,minus,zeroState]
    · apply Vec7.ext <;> simp [plus,minus,zeroState,Vec7.add,Vec7.sub,Vec7.zero]
    · apply Vec7.ext <;> simp [plus,minus,zeroState,Vec7.add,Vec7.sub,Vec7.zero]
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

/-- Regular sources have no ambient zero direction. -/
theorem regular_null (s x : State) (hs : 0<A s) :
    Null s x ↔ x=zeroState := by
  constructor
  · intro h
    have hc := congrArg Fourier.c h
    have ht := congrArg Fourier.t h
    change 2*(s.a*x.b+s.b*x.a)=0 at hc
    change 2*(s.a*x.a-s.b*x.b)=0 at ht
    have ha0 : A s*x.a=0 := by unfold A; linear_combination (s.b/2)*hc+(s.a/2)*ht
    have hb0 : A s*x.b=0 := by unfold A; linear_combination (s.a/2)*hc-(s.b/2)*ht
    have ha := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt hs)
    have hb := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hs)
    let aux : State := ⟨s.a,s.b,x.u,x.v⟩
    have hp : p aux=Vec7.zero := by
      calc
        p aux = (variation s x).p := by
          apply Vec7.ext <;> simp [aux,p,variation,ha,hb,Vec7.scale,Vec7.add,Vec7.sub] <;> ring
        _ = Vec7.zero := congrArg Fourier.p h
    have hq : q aux=Vec7.zero := by
      calc
        q aux = (variation s x).q := by
          apply Vec7.ext <;> simp [aux,q,variation,ha,hb,Vec7.scale,Vec7.add] <;> ring
        _ = Vec7.zero := congrArg Fourier.q h
    have hh := ImageEquations.pq_sum aux
    rw [hp,hq,Vec7.sq_zero] at hh
    change 0+0=4*A s*(Vec7.sq x.u+Vec7.sq x.v) at hh
    have hh' : (4*A s)*(Vec7.sq x.u+Vec7.sq x.v)=0 := by linarith only [hh]
    have hn := (mul_eq_zero.mp hh').resolve_left (mul_ne_zero (by norm_num) (ne_of_gt hs))
    have hu := Vec7.sq_eq_zero (show Vec7.sq x.u=0 by linarith [Vec7.sq_nonneg x.u,Vec7.sq_nonneg x.v])
    have hv := Vec7.sq_eq_zero (show Vec7.sq x.v=0 by linarith [Vec7.sq_nonneg x.u,Vec7.sq_nonneg x.v])
    exact State.ext ha hb hu hv
  · rintro rfl; exact null_zero s

private theorem critical_scalar_null (s x : State) (hs : IsUnitSource s)
    (hA : A s=0) (h : Null s x) : x.a=0 ∧ x.b=0 := by
  obtain ⟨ha,hb⟩ := scalar_zero s hA
  let aux : State := ⟨x.a,x.b,s.u,s.v⟩
  have hp : p aux=Vec7.zero := by
    calc
      p aux = (variation s x).p := by
        apply Vec7.ext <;> simp [aux,p,variation,ha,hb,Vec7.scale,Vec7.add,Vec7.sub] <;> ring
      _ = Vec7.zero := congrArg Fourier.p h
  have hq : q aux=Vec7.zero := by
    calc
      q aux = (variation s x).q := by
        apply Vec7.ext <;> simp [aux,q,variation,ha,hb,Vec7.scale,Vec7.add] <;> ring
      _ = Vec7.zero := congrArg Fourier.q h
  change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
  have hu : Vec7.sq s.u+Vec7.sq s.v=1 := by linarith
  have hh := ImageEquations.pq_sum aux
  rw [hp,hq,Vec7.sq_zero] at hh
  change 0+0=4*A aux*(Vec7.sq s.u+Vec7.sq s.v) at hh
  rw [hu,mul_one] at hh
  exact scalar_zero aux (by linarith only [hh])

private theorem null_cross (s x : State) (h : Null s x) :
    Vec7.add (Vec7.cross x.u s.v) (Vec7.cross s.u x.v)=Vec7.zero :=
  (scale_vec_zero_iff (-2) (by norm_num) _).mp (congrArg Fourier.z h)

private theorem null_dot_constraints (s x : State) (hs : IsUnitSource s) (hA : A s=0)
    (h : Null s x) : Vec7.dot s.u x.u=0 ∧ Vec7.dot s.v x.v=0 ∧
      Vec7.dot x.u s.v+Vec7.dot s.u x.v=0 := by
  obtain ⟨ha,hb⟩ := scalar_zero s hA
  have ht := null_tangent s x h
  simp only [innerState,ha,hb,zero_mul,zero_add] at ht
  have hd := congrArg Fourier.d h
  change 2*(Vec7.dot s.u x.u-Vec7.dot s.v x.v)=0 at hd
  have hxi := congrArg Fourier.xi h
  change 2*(Vec7.dot x.u s.v+Vec7.dot s.u x.v)=0 at hxi
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Polarization of u·(u×v)=0. -/
private theorem orth_linear (u v X Y : Vec7) :
    Vec7.dot X (Vec7.cross u v)+
      Vec7.dot u (Vec7.add (Vec7.cross X v) (Vec7.cross u Y))=0 := by
  simp only [Vec7.dot,Vec7.cross,Vec7.add]
  ring

/-- Polarization of u×(u×v)=(u·v)u-|u|²v. -/
private theorem double_linear (u v X Y : Vec7) :
    Vec7.add (Vec7.cross X (Vec7.cross u v))
      (Vec7.cross u (Vec7.add (Vec7.cross X v) (Vec7.cross u Y))) =
    Vec7.sub (Vec7.add (Vec7.scale (Vec7.dot X v+Vec7.dot u Y) u)
      (Vec7.scale (Vec7.dot u v) X))
      (Vec7.add (Vec7.scale (2*Vec7.dot u X) v) (Vec7.scale (Vec7.sq u) Y)) := by
  apply Vec7.ext <;> simp only [Vec7.cross,Vec7.dot,Vec7.sq,Vec7.scale,Vec7.add,Vec7.sub] <;> ring

private theorem graph_add (u v X Y : Vec7) :
    graph u v (Vec7.add X Y)=Vec7.add (graph u v X) (graph u v Y) := by
  apply Vec7.ext <;> simp only [graph,Vec7.cross,Vec7.scale,Vec7.add,Vec7.sub] <;> ring
private theorem graph_sub (u v X Y : Vec7) :
    graph u v (Vec7.sub X Y)=Vec7.sub (graph u v X) (graph u v Y) := by
  apply Vec7.ext <;> simp only [graph,Vec7.cross,Vec7.scale,Vec7.add,Vec7.sub] <;> ring

private theorem sq_scale (a : ℝ) (x : Vec7) :
    Vec7.sq (Vec7.scale a x)=a^2*Vec7.sq x := by simp only [Vec7.sq,Vec7.scale]; ring
private theorem sq_sub (x y : Vec7) :
    Vec7.sq (Vec7.sub x y)=Vec7.sq x+Vec7.sq y-2*Vec7.dot x y := by
  simp only [Vec7.sq,Vec7.sub,Vec7.dot]; ring

/-- The fiber graph has the same normalized Gram data on its entire
orthogonal linear domain, without a unit-length assumption. -/
theorem graph_data (u v X : Vec7) (hr : Vec7.sq u≠0)
    (hx : Vec7.dot X (Vec7.cross u v)=0) :
    Vec7.dot X (graph u v X)=Vec7.sq X*Vec7.dot u v/Vec7.sq u ∧
    Vec7.cross X (graph u v X)=Vec7.scale (Vec7.sq X/Vec7.sq u) (Vec7.cross u v) ∧
    Vec7.sq (graph u v X)=Vec7.sq X*Vec7.sq v/Vec7.sq u := by
  refine ⟨?_,?_,?_⟩
  · rw [graph,Vec7.dot_scale_right,Vec7.dot_sub_right,Vec7.dot_scale_right,
      Vec7.dot_self,Vec7.dot_cross_left]
    ring
  · rw [graph,Vec7.cross_scale_right,Vec7.cross_sub_right,Vec7.cross_scale_right,
      Vec7.cross_self,Vec7.cross_double,hx]
    apply Vec7.ext <;> simp only [Vec7.scale,Vec7.sub,Vec7.zero] <;> ring
  · have hh : Vec7.sq (Vec7.sub (Vec7.scale (Vec7.dot u v) X)
        (Vec7.cross X (Vec7.cross u v))) =
        (Vec7.dot u v)^2*Vec7.sq X+Vec7.sq X*Vec7.sq (Vec7.cross u v) := by
      rw [sq_sub,sq_scale,Vec7.dot_scale_left,Vec7.dot_cross_left,
        Vec7.cross_norm X (Vec7.cross u v),hx]
      ring
    rw [graph,sq_scale,hh,Vec7.cross_norm u v]
    field_simp [hr] <;> ring

/-- Full critical directional kernel when the first imaginary component is
nonzero. For nonzero axis the free vector is perpendicular to two independent
vectors; at a zero axis there is only one nontrivial constraint. -/
theorem critical_graph_null (s x : State) (hs : IsUnitSource s) (hA : A s=0)
    (hr : Vec7.sq s.u≠0) :
    Null s x ↔ (x.a=0 ∧ x.b=0 ∧ Vec7.dot s.u x.u=0 ∧
      Vec7.dot x.u (Vec7.cross s.u s.v)=0 ∧ x.v=graph s.u s.v x.u) := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := critical_scalar_null s x hs hA h
    obtain ⟨hu,_,hxi⟩ := null_dot_constraints s x hs hA h
    have hc := null_cross s x h
    have ho := orth_linear s.u s.v x.u x.v
    rw [hc,Vec7.dot_zero_right,add_zero] at ho
    have hh := double_linear s.u s.v x.u x.v
    rw [hc,Vec7.cross_zero_right,hxi,hu,mul_zero] at hh
    have he : Vec7.scale (Vec7.sq s.u) x.v =
        Vec7.sub (Vec7.scale (Vec7.dot s.u s.v) x.u)
          (Vec7.cross x.u (Vec7.cross s.u s.v)) := by
      apply Vec7.ext
      · have hi := congrArg Vec7.x1 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x2 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x3 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x4 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x5 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x6 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
      · have hi := congrArg Vec7.x7 hh
        simp only [Vec7.add,Vec7.sub,Vec7.scale,Vec7.zero] at hi ⊢
        linarith only [hi]
    exact ⟨ha,hb,hu,ho,Vec7.solve_scale hr he⟩
  · rintro ⟨ha,hb,hu,ho,hxv⟩
    obtain ⟨sa,sb⟩ := scalar_zero s hA
    have hsv : s.v=graph s.u s.v s.u :=
      ((gram_fiber_graph s.u s.v s.u s.v hr).mp ⟨rfl,rfl,rfl,rfl⟩).2.2
    have hplus : (plus s x).v=graph s.u s.v (plus s x).u := by
      change Vec7.add s.v x.v=graph s.u s.v (Vec7.add s.u x.u)
      rw [graph_add,← hsv,← hxv]
    have hminus : (minus s x).v=graph s.u s.v (minus s x).u := by
      change Vec7.sub s.v x.v=graph s.u s.v (Vec7.sub s.u x.u)
      rw [graph_sub,← hsv,← hxv]
    have h0 := Vec7.dot_cross_left s.u s.v
    have hpo : Vec7.dot (plus s x).u (Vec7.cross s.u s.v)=0 := by
      simp only [plus,Vec7.dot,Vec7.add] at h0 ho ⊢
      linear_combination h0+ho
    have hmo : Vec7.dot (minus s x).u (Vec7.cross s.u s.v)=0 := by
      have hh := Vec7.dot_cross_left s.u s.v
      simp only [minus,Vec7.dot,Vec7.sub] at hh ho ⊢
      linear_combination hh-ho
    have hun : Vec7.sq (plus s x).u=Vec7.sq (minus s x).u := by
      simp only [plus,minus,Vec7.sq,Vec7.add,Vec7.sub,Vec7.dot] at hu ⊢
      linear_combination 4*hu
    obtain ⟨hpd,hpc,hpn⟩ := graph_data s.u s.v (plus s x).u hr hpo
    obtain ⟨hmd,hmc,hmn⟩ := graph_data s.u s.v (minus s x).u hr hmo
    rw [← hplus,hun] at hpd hpc hpn
    rw [← hminus] at hmd hmc hmn
    have hvn := hpn.trans hmn.symm
    have hd := hpd.trans hmd.symm
    have hc := hpc.trans hmc.symm
    apply (null_iff_triple s x).mpr
    apply fourier_sameTriple
    apply Fourier.ext
    · simp [fourier,c,plus,minus,sa,sb,ha,hb]
    · simp [fourier,t,plus,minus,sa,sb,ha,hb]
    · change Vec7.sq (plus s x).u-Vec7.sq (plus s x).v =
        Vec7.sq (minus s x).u-Vec7.sq (minus s x).v
      rw [hun,hvn]
    · change 2*Vec7.dot (plus s x).u (plus s x).v=2*Vec7.dot (minus s x).u (minus s x).v
      rw [hd]
    · change Vec7.scale (-2) (Vec7.cross (plus s x).u (plus s x).v)=
        Vec7.scale (-2) (Vec7.cross (minus s x).u (minus s x).v)
      rw [hc]
    · apply Vec7.ext <;> simp [fourier,p,plus,minus,sa,sb,ha,hb,Vec7.scale,Vec7.add,Vec7.sub]
    · apply Vec7.ext <;> simp [fourier,q,plus,minus,sa,sb,ha,hb,Vec7.scale,Vec7.add]

theorem critical_collinear_null (s x : State) (hs : IsUnitSource s) (hA : A s=0)
    (hr : Vec7.sq s.u≠0) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    Null s x ↔ (x.a=0 ∧ x.b=0 ∧ Vec7.dot s.u x.u=0 ∧
      x.v=Vec7.scale (Vec7.dot s.u s.v/Vec7.sq s.u) x.u) := by
  rw [critical_graph_null s x hs hA hr,hw,Vec7.dot_zero_right]
  have hg : graph s.u s.v x.u=Vec7.scale (Vec7.dot s.u s.v/Vec7.sq s.u) x.u := by
    rw [graph,hw,Vec7.cross_zero_right]
    apply Vec7.ext <;> simp only [Vec7.sub,Vec7.scale,Vec7.zero] <;> ring
  rw [hg]
  simp

/-- The collinear endpoint where u=0. -/
theorem critical_endpoint_null (s x : State) (hs : IsUnitSource s) (hA : A s=0)
    (hu : s.u=Vec7.zero) :
    Null s x ↔ (x.a=0 ∧ x.b=0 ∧ x.u=Vec7.zero ∧ Vec7.dot s.v x.v=0) := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := critical_scalar_null s x hs hA h
    obtain ⟨_,hv,hxi⟩ := null_dot_constraints s x hs hA h
    have hcross := null_cross s x h
    rw [hu,Vec7.dot_zero_left,add_zero] at hxi
    rw [hu,Vec7.cross_zero_left] at hcross
    have hc : Vec7.cross x.u s.v=Vec7.zero := by
      have he : Vec7.add (Vec7.cross x.u s.v) Vec7.zero=Vec7.cross x.u s.v := by
        apply Vec7.ext <;> simp [Vec7.add,Vec7.zero]
      rwa [he] at hcross
    change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
    rw [hA,hu,Vec7.sq_zero] at hs
    have hnorm := Vec7.cross_norm x.u s.v
    rw [hc,Vec7.sq_zero,hxi] at hnorm
    have hvs : Vec7.sq s.v=1 := by linarith
    rw [hvs] at hnorm
    exact ⟨ha,hb,Vec7.sq_eq_zero (by linarith),hv⟩
  · rintro ⟨ha,hb,hxu,hv⟩
    obtain ⟨sa,sb⟩ := scalar_zero s hA
    unfold Null
    apply Fourier.ext
    · simp [variation,zeroFourier,sa,sb,ha,hb]
    · simp [variation,zeroFourier,sa,sb,ha,hb]
    · simp [variation,zeroFourier,hu,hxu,Vec7.dot_zero_left,hv]
    · simp [variation,zeroFourier,hu,hxu,Vec7.dot_zero_left]
    · apply Vec7.ext <;> simp [variation,zeroFourier,hu,hxu,
        Vec7.cross_zero_left,Vec7.cross,Vec7.add,Vec7.scale,Vec7.zero]
    · apply Vec7.ext <;> simp [variation,zeroFourier,sa,sb,ha,hb,Vec7.scale,Vec7.add,Vec7.sub,Vec7.zero]
    · apply Vec7.ext <;> simp [variation,zeroFourier,sa,sb,ha,hb,Vec7.scale,Vec7.add,Vec7.zero]

end
end DirectionalKernel
end SedenionicHopf
