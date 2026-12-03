import SedenionicHopf.Fibers

/-!
# Exact real image equations (Proposition 4.2)
The seven Fourier quantities, including the three imaginary vectors, satisfy
necessary and sufficient equations for a real unit source. Both the positive
scalar-weight branch and the critical branch are constructed explicitly.
-/
namespace SedenionicHopf
namespace ImageEquations
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem sq_scale (k : ℝ) (u : Vec7) :
    Vec7.sq (Vec7.scale k u) = k^2 * Vec7.sq u := by
  simp only [Vec7.sq, Vec7.scale]
  ring

theorem pq_sum (s : State) :
    Vec7.sq (p s) + Vec7.sq (q s) =
      4*A s*(Vec7.sq s.u + Vec7.sq s.v) := by
  simp only [p,q,A,Vec7.sq,Vec7.add,Vec7.sub,Vec7.scale]
  ring

theorem pq_difference (s : State) :
    Vec7.sq (q s) - Vec7.sq (p s) = 4*(t s*d s+c s*xi s) := by
  simp only [p,q,t,d,c,xi,Vec7.sq,Vec7.dot,Vec7.add,Vec7.sub,Vec7.scale]
  ring

theorem pq_dot (s : State) :
    2*Vec7.dot (p s) (q s) = 4*(c s*d s-t s*xi s) := by
  simp only [p,q,c,d,t,xi,Vec7.sq,Vec7.dot,Vec7.add,Vec7.sub,Vec7.scale]
  ring

theorem pq_cross (s : State) :
    Vec7.scale (2*A s) (z s) = Vec7.scale (-1) (Vec7.cross (p s) (q s)) := by
  apply Vec7.ext <;>
    simp only [A,z,p,q,Vec7.cross,Vec7.scale,Vec7.add,Vec7.sub] <;> ring

theorem gram_norm (s : State) :
    Vec7.sq (z s) + (d s)^2 + (xi s)^2 =
      (Vec7.sq s.u+Vec7.sq s.v)^2 := by
  rw [z,sq_scale,Vec7.cross_norm]
  unfold d xi
  ring

/-- This predicate is the real semialgebraic system (4.5). -/
def Valid (f : Fourier) (a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ a^2 = f.c^2+f.t^2 ∧
  Vec7.sq f.p+Vec7.sq f.q = 4*a*(1-a) ∧
  Vec7.sq f.q-Vec7.sq f.p = 4*(f.t*f.d+f.c*f.xi) ∧
  2*Vec7.dot f.p f.q = 4*(f.c*f.d-f.t*f.xi) ∧
  Vec7.scale (2*a) f.z = Vec7.scale (-1) (Vec7.cross f.p f.q) ∧
  Vec7.sq f.z+f.d^2+f.xi^2 = (1-a)^2

theorem necessary (s : State) (hs : IsUnitSource s) :
    Valid (fourier s) (A s) := by
  change A s+Vec7.sq s.u+Vec7.sq s.v=1 at hs
  have hn : Vec7.sq s.u+Vec7.sq s.v=1-A s := by linarith
  refine ⟨A_nonneg s, ?_, (ct_identity s).symm, ?_, pq_difference s,
    pq_dot s, pq_cross s, ?_⟩
  · linarith [Vec7.sq_nonneg s.u,Vec7.sq_nonneg s.v]
  · change Vec7.sq (p s)+Vec7.sq (q s)=4*A s*(1-A s)
    rw [pq_sum,hn]
  · change Vec7.sq (z s)+(d s)^2+(xi s)^2=(1-A s)^2
    rw [gram_norm,hn]

private theorem scalar_zero_of_sq (x : ℝ) (h : x^2=0) : x=0 := by
  exact (mul_eq_zero.mp (show x*x=0 by nlinarith only [h])).elim id id

/-- A real square root of the complex number t+i c, with its prescribed norm. -/
theorem scalar_lift (a C T : ℝ) (ha : 0 ≤ a) (hct : a^2=C^2+T^2) :
    ∃ α β : ℝ, α^2+β^2=a ∧ 2*α*β=C ∧ α^2-β^2=T := by
  have hap : 0 ≤ a+T := by
    by_contra! h
    have hh := mul_pos (show 0<a-T by linarith) (show 0< -(a+T) by linarith)
    nlinarith only [hh,hct,_root_.sq_nonneg C]
  by_cases hz : a+T=0
  · have ht : T = -a := by linarith
    have hc : C=0 := scalar_zero_of_sq C (by rw [ht] at hct; nlinarith only [hct])
    refine ⟨0, Real.sqrt a, ?_, ?_, ?_⟩
    · simp [Real.sq_sqrt ha]
    · simp [hc]
    · simp [ht, Real.sq_sqrt ha]
  · have hap' : 0<a+T := lt_of_le_of_ne hap (Ne.symm hz)
    let α := Real.sqrt ((a+T)/2)
    have hα : α^2=(a+T)/2 := Real.sq_sqrt (by linarith)
    have hαp : 0<α := Real.sqrt_pos.2 (by linarith)
    let β := C/(2*α)
    have hab : 2*α*β=C := by
      dsimp only [β]
      field_simp [ne_of_gt hαp]
    have hβ : β^2=(a-T)/2 := by
      have hh : 4*α^2*β^2=C^2 := by
        calc
          _ = (2*α*β)^2 := by ring
          _ = C^2 := by rw [hab]
      have hzero : (2*(a+T))*(β^2-(a-T)/2)=0 := by
        linear_combination hh-4*β^2*hα-hct
      have hn : 2*(a+T) ≠ 0 := mul_ne_zero (by norm_num) hz
      have hd := (mul_eq_zero.mp hzero).resolve_left hn
      linarith
    exact ⟨α,β,by linarith,hab,by linarith⟩

private theorem inverse_p {a α β P Q : ℝ} (ha : a≠0) (hab : α^2+β^2=a) :
    2*(β*((1/(2*a))*(β*P+α*Q))-α*((1/(2*a))*((-α)*P+β*Q)))=P := by
  calc
    _ = ((α^2+β^2)/a)*P := by field_simp [ha] <;> ring
    _ = P := by rw [hab,div_self ha,one_mul]

private theorem inverse_q {a α β P Q : ℝ} (ha : a≠0) (hab : α^2+β^2=a) :
    2*(α*((1/(2*a))*(β*P+α*Q))+β*((1/(2*a))*((-α)*P+β*Q)))=Q := by
  calc
    _ = ((α^2+β^2)/a)*Q := by field_simp [ha] <;> ring
    _ = Q := by rw [hab,div_self ha,one_mul]

/-- Sufficiency on the regular part; the final norm equation is redundant there. -/
theorem regular_sufficient (f : Fourier) (a : ℝ) (ha : 0<a)
    (hct : a^2=f.c^2+f.t^2)
    (hsum : Vec7.sq f.p+Vec7.sq f.q=4*a*(1-a))
    (hdiff : Vec7.sq f.q-Vec7.sq f.p=4*(f.t*f.d+f.c*f.xi))
    (hdot : 2*Vec7.dot f.p f.q=4*(f.c*f.d-f.t*f.xi))
    (hcross : Vec7.scale (2*a) f.z=Vec7.scale (-1) (Vec7.cross f.p f.q)) :
    ∃ s : State, IsUnitSource s ∧ fourier s=f ∧ A s=a := by
  obtain ⟨α,β,hab,hc,ht⟩ := scalar_lift a f.c f.t ha.le hct
  let s : State :=
    ⟨α,β, Vec7.scale (1/(2*a)) (Vec7.add (Vec7.scale β f.p) (Vec7.scale α f.q)),
       Vec7.scale (1/(2*a)) (Vec7.add (Vec7.scale (-α) f.p) (Vec7.scale β f.q))⟩
  have hA : A s=a := hab
  have hC : c s=f.c := hc
  have hT : t s=f.t := ht
  have hp : p s=f.p := by
    apply Vec7.ext <;> simp only [s,p,Vec7.scale,Vec7.add,Vec7.sub] <;>
      exact inverse_p (ne_of_gt ha) hab
  have hq : q s=f.q := by
    apply Vec7.ext <;> simp only [s,q,Vec7.scale,Vec7.add] <;>
      exact inverse_q (ne_of_gt ha) hab
  have hnorm := pq_sum s
  rw [hp,hq,hA,hsum] at hnorm
  have hn0 : (4*a)*(Vec7.sq s.u+Vec7.sq s.v-(1-a))=0 := by
    linear_combination -hnorm
  have hn := (mul_eq_zero.mp hn0).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt ha))
  have hs : IsUnitSource s := by
    change A s+Vec7.sq s.u+Vec7.sq s.v=1
    rw [hA]
    linarith
  have he1 := pq_difference s
  have he2 := pq_dot s
  rw [hp,hq,hC,hT] at he1 he2
  have h1 : f.t*(d s-f.d)+f.c*(xi s-f.xi)=0 := by
    linear_combination (hdiff-he1)/4
  have h2 : f.c*(d s-f.d)-f.t*(xi s-f.xi)=0 := by
    linear_combination (hdot-he2)/4
  have hd0 : a^2*(d s-f.d)=0 := by
    linear_combination f.t*h1+f.c*h2+(d s-f.d)*hct
  have hx0 : a^2*(xi s-f.xi)=0 := by
    linear_combination f.c*h1-f.t*h2+(xi s-f.xi)*hct
  have hd : d s=f.d := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left (pow_ne_zero _ (ne_of_gt ha)))
  have hx : xi s=f.xi := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (pow_ne_zero _ (ne_of_gt ha)))
  have hz0 := pq_cross s
  rw [hA,hp,hq,← hcross] at hz0
  have hz := Vec7.scale_inj (mul_ne_zero (by norm_num : (2:ℝ)≠0) (ne_of_gt ha)) hz0
  exact ⟨s,hs,Fourier.ext hC hT hd hx hz hp hq,hA⟩

/-- A unit vector perpendicular to an arbitrary imaginary vector exists. -/
theorem perpendicular_unit (w : Vec7) : ∃ e : Vec7, Vec7.sq e=1 ∧ Vec7.dot e w=0 := by
  let R := w.x1^2+w.x2^2
  by_cases h : R=0
  · have h1 : w.x1=0 := scalar_zero_of_sq _ (by dsimp only [R] at h; nlinarith [sq_nonneg w.x2])
    refine ⟨⟨1,0,0,0,0,0,0⟩, ?_, ?_⟩
    · norm_num [Vec7.sq]
    · simp [Vec7.dot,h1]
  · have hR : 0<R := lt_of_le_of_ne (by dsimp [R]; positivity) (Ne.symm h)
    let r := Real.sqrt R
    have hr : r^2=R := Real.sq_sqrt hR.le
    have hr0 : r≠0 := ne_of_gt (Real.sqrt_pos.2 hR)
    refine ⟨Vec7.scale (1/r) ⟨-w.x2,w.x1,0,0,0,0,0⟩, ?_, ?_⟩
    · rw [sq_scale]
      have hsq : Vec7.sq ⟨-w.x2,w.x1,0,0,0,0,0⟩=R := by simp [Vec7.sq,R]; ring
      rw [hsq,← hr]
      field_simp [hr0]
    · rw [Vec7.dot_scale_left]
      simp only [Vec7.dot]
      ring

/-- The entire critical S⁸ of Fourier data is attained. -/
theorem critical_lift (Z : Vec7) (D X : ℝ)
    (hn : Vec7.sq Z+D^2+X^2=1) :
    ∃ u v : Vec7, Vec7.sq u=(1+D)/2 ∧ Vec7.sq v=(1-D)/2 ∧
      Vec7.dot u v=X/2 ∧ Vec7.cross u v=Vec7.scale (-1/2) Z := by
  let R := (1+D)/2
  have hR : 0≤R := by
    by_contra! h
    have hD : D < -1 := by dsimp only [R] at h; linarith
    have hh := mul_pos (show 0< -1-D by linarith) (show 0<1-D by linarith)
    nlinarith only [hh,hn,Vec7.sq_nonneg Z,sq_nonneg X]
  by_cases hR0 : R=0
  · have hD : D= -1 := by dsimp only [R] at hR0; linarith
    rw [hD] at hn
    have hX : X=0 := scalar_zero_of_sq _ (by nlinarith only [hn,Vec7.sq_nonneg Z,sq_nonneg X])
    have hZ : Z=Vec7.zero := Vec7.sq_eq_zero (by nlinarith only [hn,sq_nonneg X,Vec7.sq_nonneg Z])
    refine ⟨Vec7.zero,⟨1,0,0,0,0,0,0⟩, ?_, ?_, ?_, ?_⟩
    · norm_num [Vec7.sq,Vec7.zero,hD]
    · norm_num [Vec7.sq,hD]
    · simp [Vec7.dot_zero_left,hX]
    · rw [Vec7.cross_zero_left,hZ]
      apply Vec7.ext <;> norm_num [Vec7.scale,Vec7.zero]
  · let w := Vec7.scale (-1/2) Z
    obtain ⟨e,he,hew⟩ := perpendicular_unit w
    let u := Vec7.scale (Real.sqrt R) e
    have hu : Vec7.sq u=R := by
      dsimp only [u]
      rw [sq_scale,Real.sq_sqrt hR,he,mul_one]
    have huw : Vec7.dot u w=0 := by
      dsimp only [u]
      rw [Vec7.dot_scale_left,hew,mul_zero]
    let v := Vec7.scale (1/R) (Vec7.sub (Vec7.scale (X/2) u) (Vec7.cross u w))
    have hd : Vec7.dot u v=X/2 := by
      dsimp only [v]
      rw [Vec7.dot_scale_right,Vec7.dot_sub_right,Vec7.dot_scale_right,
        Vec7.dot_self,Vec7.dot_cross_left,hu]
      field_simp [hR0] <;> ring
    have hc : Vec7.cross u v=w := by
      dsimp only [v]
      rw [Vec7.cross_scale_right,Vec7.cross_sub_right,Vec7.cross_scale_right,
        Vec7.cross_self,Vec7.cross_double,huw,hu]
      apply Vec7.ext <;> simp only [Vec7.scale,Vec7.sub,Vec7.zero] <;>
        field_simp [hR0] <;> ring
    have hw : Vec7.sq w=(1/4)*Vec7.sq Z := by dsimp only [w]; rw [sq_scale]; ring
    have hh := Vec7.cross_norm u v
    rw [hc,hu,hd,hw] at hh
    have hzero : R*(Vec7.sq v-(1-D)/2)=0 := by
      dsimp only [R] at hh ⊢
      linear_combination -hh+hn/4
    have hv : Vec7.sq v=(1-D)/2 := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hR0)
    exact ⟨u,v,hu,hv,hd,hc⟩

theorem critical_sufficient (f : Fourier) (hf : Valid f 0) :
    ∃ s : State, IsUnitSource s ∧ fourier s=f ∧ A s=0 := by
  rcases hf with ⟨_,_,hct,hsum,_,_,_,hn⟩
  norm_num at hct hsum hn
  have hC : f.c=0 := scalar_zero_of_sq _ (by nlinarith only [hct,sq_nonneg f.c,sq_nonneg f.t])
  have hT : f.t=0 := scalar_zero_of_sq _ (by nlinarith only [hct,sq_nonneg f.c,sq_nonneg f.t])
  have hp : f.p=Vec7.zero := Vec7.sq_eq_zero (by linarith [Vec7.sq_nonneg f.p,Vec7.sq_nonneg f.q])
  have hq : f.q=Vec7.zero := Vec7.sq_eq_zero (by linarith [Vec7.sq_nonneg f.p,Vec7.sq_nonneg f.q])
  obtain ⟨u,v,hu,hv,hd,hz⟩ := critical_lift f.z f.d f.xi hn
  let s : State := ⟨0,0,u,v⟩
  have hA : A s=0 := by norm_num [A,s]
  refine ⟨s,?_,?_,hA⟩
  · change A s+Vec7.sq u+Vec7.sq v=1
    rw [hA,hu,hv]
    ring
  · apply Fourier.ext
    · simp [fourier,c,s,hC]
    · simp [fourier,t,s,hT]
    · change Vec7.sq u-Vec7.sq v=f.d
      rw [hu,hv]
      ring
    · change 2*Vec7.dot u v=f.xi
      rw [hd]
      ring
    · change Vec7.scale (-2) (Vec7.cross u v)=f.z
      rw [hz]
      apply Vec7.ext <;> simp only [Vec7.scale] <;> ring
    · exact (pq_zero s hA).1.trans hp.symm
    · exact (pq_zero s hA).2.trans hq.symm

/-- Proposition 4.2, including both singular branches, as an iff. -/
theorem image_iff (f : Fourier) (a : ℝ) :
    Valid f a ↔ ∃ s : State, IsUnitSource s ∧ fourier s=f ∧ A s=a := by
  constructor
  · intro h
    by_cases ha : a=0
    · subst a
      exact critical_sufficient f h
    · rcases h with ⟨ha0,_,hct,hsum,hdiff,hdot,hcross,_⟩
      exact regular_sufficient f a (lt_of_le_of_ne ha0 (Ne.symm ha)) hct hsum hdiff hdot hcross
  · rintro ⟨s,hs,hf,ha⟩
    rw [← hf,← ha]
    exact necessary s hs

end
end ImageEquations
end SedenionicHopf
