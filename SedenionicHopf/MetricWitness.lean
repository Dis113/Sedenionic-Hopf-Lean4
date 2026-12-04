import SedenionicHopf.AnalyticDerivative
import SedenionicHopf.MatrixBridge

/-!
# Exact metric–witness identity (Lemma 6.1)

We derive the identity by extracting the quadratic term of the exact
Hopf norm identity at plus/minus directions. This avoids any assumption
about singular values or an unproved orthonormal frame. It is then
applied to the already verified Fréchet derivative on the tangent
hyperplane of the real source sphere.
-/
namespace SedenionicHopf
namespace MetricWitness
open DirectionalKernel JacobianRank AnalyticDerivative Witness MatrixWitness MatrixBridge
open scoped Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

def badd (u v : Block) : Block :=
  ⟨u.re+v.re,Vec7.add u.im v.im,u.height+v.height⟩
def bsub (u v : Block) : Block :=
  ⟨u.re-v.re,Vec7.sub u.im v.im,u.height-v.height⟩

theorem norm_plus (s x : State) :
    sourceSq (plus s x)=sourceSq s+sourceSq x+2*innerState s x := by
  simp only [sourceSq,A,plus,innerState,Vec7.sq,Vec7.add,Vec7.dot]
  ring

theorem norm_minus (s x : State) :
    sourceSq (minus s x)=sourceSq s+sourceSq x-2*innerState s x := by
  simp only [sourceSq,A,minus,innerState,Vec7.sq,Vec7.sub,Vec7.dot]
  ring

theorem norm_pair (a b v : Block) :
    blockSq (badd (badd a b) v)+blockSq (bsub (badd a b) v)=
      2*(blockSq a+blockSq b+2*blockDot a b+blockSq v) := by
  simp only [blockSq,badd,bsub,blockDot,Vec7.sq,Vec7.add,Vec7.sub,Vec7.dot]
  ring

theorem h0_plus (s x : State) :
    h0 (plus s x)=badd (badd (h0 s) (h0 x)) (block0 (variation s x)) := by
  apply Block.ext
  all_goals try apply Vec7.ext
  all_goals simp only [h0,block0,fourier,c,t,d,xi,z,p,q,plus,variation,badd,
    Vec7.sq,Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring

theorem h0_minus (s x : State) :
    h0 (minus s x)=bsub (badd (h0 s) (h0 x)) (block0 (variation s x)) := by
  apply Block.ext
  all_goals try apply Vec7.ext
  all_goals simp only [h0,block0,fourier,c,t,d,xi,z,p,q,minus,variation,badd,bsub,
    Vec7.sq,Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring

def hRot (r : ℝ) (s : State) : Block := blockRot r (fourier s)

theorem hRot_plus (r : ℝ) (s x : State) :
    hRot r (plus s x)=badd (badd (hRot r s) (hRot r x)) (blockRot r (variation s x)) := by
  apply Block.ext
  all_goals try apply Vec7.ext
  all_goals simp only [hRot,blockRot,fourier,c,t,d,xi,z,p,q,plus,variation,badd,
    Vec7.sq,Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring

theorem hRot_minus (r : ℝ) (s x : State) :
    hRot r (minus s x)=bsub (badd (hRot r s) (hRot r x)) (blockRot r (variation s x)) := by
  apply Block.ext
  all_goals try apply Vec7.ext
  all_goals simp only [hRot,blockRot,fourier,c,t,d,xi,z,p,q,minus,variation,badd,bsub,
    Vec7.sq,Vec7.dot,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring

theorem norm_hRot (r : ℝ) (hr : r^2=3) (s : State) :
    blockSq (hRot r s)=(sourceSq s)^2 := by
  change blockSq (blockRot r (fourier s))=_
  rw [← h0_rotate r hr,hopf_norm,rotate_norm r hr]

/-- A general consequence of the exact quadratic norm identity. -/
theorem metric_coefficient (h : State → Block) (s x : State) (v : Block)
    (hn : ∀ a, blockSq (h a)=(sourceSq a)^2)
    (hp : h (plus s x)=badd (badd (h s) (h x)) v)
    (hm : h (minus s x)=bsub (badd (h s) (h x)) v) :
    blockSq v=2*sourceSq s*sourceSq x-2*blockDot (h s) (h x)+4*(innerState s x)^2 := by
  have H := congrArg₂ (fun a b : ℝ => a+b) (hn (plus s x)) (hn (minus s x))
  dsimp only at H
  rw [hp,hm,norm_pair,hn s,hn x,norm_plus,norm_minus] at H
  linear_combination H/2

theorem metric0 (s x : State) :
    blockSq (block0 (variation s x))=
      2*sourceSq s*sourceSq x-2*blockDot (h0 s) (h0 x)+4*(innerState s x)^2 :=
  metric_coefficient h0 s x _ hopf_norm (h0_plus s x) (h0_minus s x)

theorem metricRot (r : ℝ) (hr : r^2=3) (s x : State) :
    blockSq (blockRot r (variation s x))=
      2*sourceSq s*sourceSq x-2*blockDot (hRot r s) (hRot r x)+4*(innerState s x)^2 :=
  metric_coefficient (hRot r) s x _ (norm_hRot r hr) (hRot_plus r s x) (hRot_minus r s x)

theorem metric1 (s x : State) :
    blockSq (blockRot rho (variation s x))=
      2*sourceSq s*sourceSq x-2*blockDot (h1 s) (h1 x)+4*(innerState s x)^2 :=
  metricRot rho rho_sq s x

theorem metric2 (s x : State) :
    blockSq (blockRot (-rho) (variation s x))=
      2*sourceSq s*sourceSq x-2*blockDot (h2 s) (h2 x)+4*(innerState s x)^2 :=
  metricRot (-rho) (by nlinarith only [rho_sq]) s x

def sqB (x : BlockCoords) : ℝ := blockSq (unpackB x)
def sqTriple (x : TripleCoords) : ℝ := sqB x.1+sqB x.2.1+sqB x.2.2
def sqPair (x : PairCoords) : ℝ := sqB x.1+sqB x.2

@[simp] theorem unpack_packB (b : Block) : unpackB (packB b)=b := by cases b; rfl

theorem deriv_triple (s : State) (x : tangent s) :
    tangentDerivative marked s x=
      (packB (block0 (variation s (unpack16 x.1))),
       packB (blockRot rho (variation s (unpack16 x.1))),
       packB (blockRot (-rho) (variation s (unpack16 x.1)))) := by
  rw [tangentDerivative_eq]
  change marked (packF (variation s (unpack16 x.1)))=_
  simp [marked,mark0,mark1,mark2,markRot,LinearMap.prod_apply]

theorem deriv_pair01 (s : State) (x : tangent s) :
    tangentDerivative marked01 s x=
      (packB (block0 (variation s (unpack16 x.1))),
       packB (blockRot rho (variation s (unpack16 x.1)))) := by
  rw [tangentDerivative_eq]
  change marked01 (packF (variation s (unpack16 x.1)))=_
  simp [marked01,mark0,mark1,markRot,LinearMap.prod_apply]

theorem deriv_pair12 (s : State) (x : tangent s) :
    tangentDerivative marked12 s x=
      (packB (blockRot rho (variation s (unpack16 x.1))),
       packB (blockRot (-rho) (variation s (unpack16 x.1)))) := by
  rw [tangentDerivative_eq]
  change marked12 (packF (variation s (unpack16 x.1)))=_
  simp [marked12,mark1,mark2,markRot,LinearMap.prod_apply]

theorem deriv_pair20 (s : State) (x : tangent s) :
    tangentDerivative marked20 s x=
      (packB (blockRot (-rho) (variation s (unpack16 x.1))),
       packB (block0 (variation s (unpack16 x.1)))) := by
  rw [tangentDerivative_eq]
  change marked20 (packF (variation s (unpack16 x.1)))=_
  simp [marked20,mark0,mark2,markRot,LinearMap.prod_apply]

theorem tangent_orth (s : State) (x : tangent s) : innerState s (unpack16 x.1)=0 :=
  LinearMap.mem_ker.mp x.2

/-- The actual pullback metric of all three observations is twice the
quadratic expectation of their witness. -/
theorem metric_witness_triple (s : State) (hs : IsUnitSource s) (x : tangent s) :
    sqTriple (tangentDerivative marked s x)=2*eval (W3 s) (unpack16 x.1) := by
  rw [deriv_triple]
  simp only [sqTriple,sqB,unpack_packB]
  rw [metric0,metric1,metric2,eval_W3]
  change sourceSq s=1 at hs
  rw [hs,tangent_orth s x]
  unfold tripleEval
  ring

theorem metric_witness_pair01 (s : State) (hs : IsUnitSource s) (x : tangent s) :
    sqPair (tangentDerivative marked01 s x)=2*eval (W2 s) (unpack16 x.1) := by
  rw [deriv_pair01]
  simp only [sqPair,sqB,unpack_packB]
  rw [metric0,metric1,eval_W2]
  change sourceSq s=1 at hs
  rw [hs,tangent_orth s x]
  unfold pairEval
  ring

def W12 (s : State) : Mat16 := (1-K1 s)+(1-K2 s)
def W20 (s : State) : Mat16 := (1-K2 s)+(1-K0 s)

theorem metric_witness_pair12 (s : State) (hs : IsUnitSource s) (x : tangent s) :
    sqPair (tangentDerivative marked12 s x)=2*eval (W12 s) (unpack16 x.1) := by
  rw [deriv_pair12]
  simp only [sqPair,sqB,unpack_packB]
  rw [metric1,metric2]
  simp only [W12,eval_add,eval_sub,eval_one,eval_K1,eval_K2]
  change sourceSq s=1 at hs
  rw [hs,tangent_orth s x]
  ring

theorem metric_witness_pair20 (s : State) (hs : IsUnitSource s) (x : tangent s) :
    sqPair (tangentDerivative marked20 s x)=2*eval (W20 s) (unpack16 x.1) := by
  rw [deriv_pair20]
  simp only [sqPair,sqB,unpack_packB]
  rw [metric2,metric0]
  simp only [W20,eval_add,eval_sub,eval_one,eval_K2,eval_K0]
  change sourceSq s=1 at hs
  rw [hs,tangent_orth s x]
  ring

end
end MetricWitness
end SedenionicHopf
