import SedenionicHopf.Core

/-! Theorem 4.3: Euclidean pair-to-triple completion.
The proof uses the elementary diameter identity for a skew equation,
not an assumed matrix inverse or an assumed Hölder estimate. -/
namespace SedenionicHopf
namespace Completion
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

local infixl:65 " +ᵥ " => Vec7.add
local infixl:65 " -ᵥ " => Vec7.sub
local infixr:73 " •ᵥ " => Vec7.scale

private theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hxy
  have hp := mul_pos (sub_pos.mpr hxy) (show 0 < x+y by linarith)
  nlinarith only [hp,h]

def length (u : Vec7) : ℝ := Real.sqrt (Vec7.sq u)

theorem length_nonneg (u : Vec7) : 0 ≤ length u := Real.sqrt_nonneg _
theorem length_sq (u : Vec7) : length u ^ 2 = Vec7.sq u :=
  Real.sq_sqrt (Vec7.sq_nonneg u)

theorem sq_add (u v : Vec7) : Vec7.sq (u +ᵥ v) = Vec7.sq u + Vec7.sq v + 2*Vec7.dot u v := by
  simp only [Vec7.sq, Vec7.add, Vec7.dot] <;> ring

theorem sq_sub (u v : Vec7) : Vec7.sq (u -ᵥ v) = Vec7.sq u + Vec7.sq v - 2*Vec7.dot u v := by
  simp only [Vec7.sq, Vec7.sub, Vec7.dot] <;> ring

theorem sq_scale (a : ℝ) (u : Vec7) : Vec7.sq (a •ᵥ u) = a^2*Vec7.sq u := by
  simp only [Vec7.sq, Vec7.scale] <;> ring

theorem length_scale (a : ℝ) (u : Vec7) : length (a •ᵥ u) = |a| * length u := by
  have h : length (a •ᵥ u)^2 = (|a| * length u)^2 := by
    rw [length_sq, sq_scale, mul_pow, sq_abs, length_sq]
  exact le_antisymm (le_of_sq (mul_nonneg (abs_nonneg _) (length_nonneg _)) h.le)
    (le_of_sq (length_nonneg _) h.ge)

theorem dot_le (u v : Vec7) : Vec7.dot u v ≤ length u * length v := by
  have h := Vec7.cross_norm u v
  have h' : (Vec7.dot u v)^2 ≤ (length u * length v)^2 := by
    rw [mul_pow, length_sq, length_sq]
    linarith [Vec7.sq_nonneg (Vec7.cross u v)]
  exact le_of_sq (mul_nonneg (length_nonneg _) (length_nonneg _)) h'

theorem length_add (u v : Vec7) : length (u +ᵥ v) ≤ length u + length v := by
  apply le_of_sq (add_nonneg (length_nonneg _) (length_nonneg _))
  rw [length_sq, sq_add]
  nlinarith only [dot_le u v, length_sq u, length_sq v]

theorem length_sub (u v : Vec7) : length (u -ᵥ v) ≤ length u + length v := by
  have h : u -ᵥ v = u +ᵥ ((-1 : ℝ) •ᵥ v) := by
    apply Vec7.ext <;> simp only [Vec7.add, Vec7.sub, Vec7.scale] <;> ring
  rw [h]
  calc
    _ ≤ length u + length ((-1 : ℝ) •ᵥ v) := length_add _ _
    _ = _ := by rw [length_scale]; norm_num

theorem length_sub_symm (u v : Vec7) : length (u -ᵥ v) = length (v -ᵥ u) := by
  unfold length
  congr 1
  simp only [Vec7.sq, Vec7.sub] <;> ring

theorem length_rev (u v : Vec7) : |length u - length v| ≤ length (u -ᵥ v) := by
  have hu : u = (u -ᵥ v) +ᵥ v := by
    apply Vec7.ext <;> simp only [Vec7.add, Vec7.sub] <;> ring
  have hv : v = (v -ᵥ u) +ᵥ u := by
    apply Vec7.ext <;> simp only [Vec7.add, Vec7.sub] <;> ring
  have h1 := length_add (u -ᵥ v) v
  have h2 := length_add (v -ᵥ u) u
  rw [← hu] at h1
  rw [← hv, length_sub_symm v u] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem length_cross (u v : Vec7) : length (Vec7.cross u v) ≤ length u * length v := by
  apply le_of_sq (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [length_sq, Vec7.cross_norm, mul_pow, length_sq, length_sq]
  nlinarith only [sq_nonneg (Vec7.dot u v)]

/-- Skew resolvent estimate without division by the operator. -/
theorem skew_diameter (a : ℝ) (ha : a ≠ 0) (k D R Y : Vec7)
    (h : a •ᵥ D +ᵥ Vec7.cross k (D -ᵥ Y) = a •ᵥ R) :
    length D ≤ length R + length Y := by
  have hd := congrArg (fun v => Vec7.dot v (D -ᵥ Y)) h
  have horth := Vec7.dot_cross_right k (D -ᵥ Y)
  have he : a * Vec7.dot (D -ᵥ R) (D -ᵥ Y) = 0 := by
    simp only [Vec7.dot, Vec7.add, Vec7.scale, Vec7.sub] at hd horth ⊢
    linear_combination hd - horth
  have hz : Vec7.dot (D -ᵥ R) (D -ᵥ Y) = 0 :=
    (mul_eq_zero.mp he).resolve_left ha
  let B := (2 : ℝ) •ᵥ D -ᵥ R -ᵥ Y
  have hb : Vec7.sq B = Vec7.sq (R -ᵥ Y) := by
    simp only [B, Vec7.sq, Vec7.scale, Vec7.sub, Vec7.dot] at hz ⊢
    linear_combination 4*hz
  have hl : length B = length (R -ᵥ Y) := by unfold length; rw [hb]
  have hD : D = (1/2 : ℝ) •ᵥ (B +ᵥ (R +ᵥ Y)) := by
    apply Vec7.ext <;> simp only [B, Vec7.scale, Vec7.add, Vec7.sub] <;> ring
  have h1 := length_add B (R +ᵥ Y)
  have h2 := length_add R Y
  have h3 := length_sub R Y
  have h4 : length D = (1/2 : ℝ)*length (B +ᵥ (R +ᵥ Y)) := by
    calc
      length D = length ((1/2 : ℝ) •ᵥ (B +ᵥ (R +ᵥ Y))) := congrArg length hD
      _ = _ := by rw [length_scale, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

/-- A two-component real vector, embedded isometrically in the coordinate space. -/
def two (x y : ℝ) : Vec7 := ⟨x,y,0,0,0,0,0⟩

theorem sq_two (x y : ℝ) : Vec7.sq (two x y) = x^2+y^2 := by simp [two, Vec7.sq]

def scalars (b : Block) : Vec7 := two b.re b.height

def blockDiffSq (b b' : Block) : ℝ :=
  Vec7.sq (scalars b -ᵥ scalars b') + Vec7.sq (b.im -ᵥ b'.im)

theorem blockDiffSq_nonneg (b b' : Block) : 0 ≤ blockDiffSq b b' := by
  exact add_nonneg (Vec7.sq_nonneg _) (Vec7.sq_nonneg _)

theorem blockDiffSq_symm (b b' : Block) : blockDiffSq b b' = blockDiffSq b' b := by
  simp only [blockDiffSq, Vec7.sq, Vec7.sub] <;> ring

def pairSq (s s' : State) : ℝ := blockDiffSq (h0 s) (h0 s') + blockDiffSq (h1 s) (h1 s')
def tripleSq (s s' : State) : ℝ := pairSq s s' + blockDiffSq (h2 s) (h2 s')
def pairDist (s s' : State) : ℝ := Real.sqrt (pairSq s s')
def tripleDist (s s' : State) : ℝ := Real.sqrt (tripleSq s s')

theorem pairSq_nonneg (s s' : State) : 0 ≤ pairSq s s' := add_nonneg (blockDiffSq_nonneg _ _) (blockDiffSq_nonneg _ _)
theorem tripleSq_nonneg (s s' : State) : 0 ≤ tripleSq s s' := add_nonneg (pairSq_nonneg _ _) (blockDiffSq_nonneg _ _)
theorem pairDist_sq (s s' : State) : pairDist s s'^2 = pairSq s s' := Real.sq_sqrt (pairSq_nonneg _ _)
theorem tripleDist_sq (s s' : State) : tripleDist s s'^2 = tripleSq s s' := Real.sq_sqrt (tripleSq_nonneg _ _)

/-- Norm of each pair component is bounded by the joint Euclidean distance. -/
theorem pair_components (s s' : State) :
    length (scalars (h0 s) -ᵥ scalars (h0 s')) ≤ pairDist s s' ∧
    length (scalars (h1 s) -ᵥ scalars (h1 s')) ≤ pairDist s s' ∧
    length ((h0 s).im -ᵥ (h0 s').im) ≤ pairDist s s' ∧
    length ((h1 s).im -ᵥ (h1 s').im) ≤ pairDist s s' := by
  have hE : 0 ≤ pairDist s s' := Real.sqrt_nonneg _
  have hn0 := Vec7.sq_nonneg (scalars (h0 s) -ᵥ scalars (h0 s'))
  have hn1 := Vec7.sq_nonneg (scalars (h1 s) -ᵥ scalars (h1 s'))
  have hi0 := Vec7.sq_nonneg ((h0 s).im -ᵥ (h0 s').im)
  have hi1 := Vec7.sq_nonneg ((h1 s).im -ᵥ (h1 s').im)
  refine ⟨le_of_sq hE ?_, le_of_sq hE ?_, le_of_sq hE ?_, le_of_sq hE ?_⟩ <;>
    rw [length_sq, pairDist_sq] <;> unfold pairSq blockDiffSq <;> linarith

/-- Uniform scalar extraction estimates; the Gram difference is actually ≤ √(2/3)E. -/
theorem scalar_bounds (s s' : State) :
    length (two (d s-d s') (xi s-xi s')) ≤ pairDist s s' ∧
    length (two (c s-c s') (t s-t s')) ≤ 2*pairDist s s' ∧
    |A s - A s'| ≤ 2*pairDist s s' ∧
    length (scalars (h2 s) -ᵥ scalars (h2 s')) ≤ 3*pairDist s s' := by
  let g := two (d s-d s') (xi s-xi s')
  let C := two (c s-c s') (t s-t s')
  let S0 := scalars (h0 s) -ᵥ scalars (h0 s')
  let S1 := scalars (h1 s) -ᵥ scalars (h1 s')
  let S2 := scalars (h2 s) -ᵥ scalars (h2 s')
  have hE : 0 ≤ pairDist s s' := Real.sqrt_nonneg _
  have hsum : Vec7.sq S0 + Vec7.sq S1 ≤ pairSq s s' := by
    unfold pairSq blockDiffSq
    dsimp only [S0,S1]
    linarith [Vec7.sq_nonneg ((h0 s).im -ᵥ (h0 s').im),Vec7.sq_nonneg ((h1 s).im -ᵥ (h1 s').im)]
  have hid : Vec7.sq (S1 -ᵥ S0) = 3*Vec7.sq g := by
    simp only [S0,S1,g,scalars,two,h0,h1,block0,blockRot,fourier,Vec7.sq,Vec7.sub]
    linear_combination ((d s-d s')^2/4 + (xi s-xi s')^2/4)*rho_sq
  have hbd : Vec7.sq (S1 -ᵥ S0) ≤ 2*(Vec7.sq S0+Vec7.sq S1) := by
    have he : Vec7.sq (S1 -ᵥ S0) + Vec7.sq (S1 +ᵥ S0) = 2*(Vec7.sq S0+Vec7.sq S1) := by
      simp only [Vec7.sq,Vec7.sub,Vec7.add] <;> ring
    linarith [Vec7.sq_nonneg (S1 +ᵥ S0)]
  have hg : length g ≤ pairDist s s' := by
    apply le_of_sq hE
    rw [length_sq,pairDist_sq]
    linarith [Vec7.sq_nonneg g]
  let B := two (xi s-xi s') (d s-d s')
  have hB : length B = length g := by unfold length; rw [show Vec7.sq B = Vec7.sq g by simp only [B,g,sq_two]; ring]
  have hC : C = S0 -ᵥ B := by
    apply Vec7.ext <;> simp only [C,S0,B,scalars,two,h0,block0,fourier,Vec7.sub] <;> ring
  have hCc : length C ≤ 2*pairDist s s' := by
    rw [hC]
    have hb := length_sub S0 B
    rw [hB] at hb
    have h0 := (pair_components s s').1
    change length S0 ≤ pairDist s s' at h0
    linarith
  have hA (s : State) : length (two (c s) (t s)) = A s := by
    unfold length; rw [sq_two,ct_identity,Real.sqrt_sq_eq_abs,abs_of_nonneg (A_nonneg s)]
  have ha := length_rev (two (c s) (t s)) (two (c s') (t s'))
  rw [hA s,hA s'] at ha
  have hcs : two (c s) (t s) -ᵥ two (c s') (t s') = C := by
    apply Vec7.ext <;> simp only [C,two,Vec7.sub] <;> ring
  rw [hcs] at ha
  let B2 := two (-(xi s-xi s')/2-rho*(d s-d s')/2) (-(d s-d s')/2+rho*(xi s-xi s')/2)
  have hB2 : length B2 = length g := by
    unfold length
    congr 1
    simp only [B2,g,sq_two]
    linear_combination ((d s-d s')^2/4+(xi s-xi s')^2/4)*rho_sq
  have he2 : S2 = C +ᵥ B2 := by
    apply Vec7.ext <;> simp only [S2,C,B2,scalars,two,h2,blockRot,fourier,Vec7.sub,Vec7.add] <;> ring
  have hs2 : length S2 ≤ 3*pairDist s s' := by
    rw [he2]
    have h := length_add C B2
    rw [hB2] at h
    linarith
  exact ⟨hg,hCc,ha.trans hCc,hs2⟩

theorem k_bound (s s' : State) : length (k s -ᵥ k s') ≤ 2*pairDist s s' := by
  let X0 := (h0 s).im -ᵥ (h0 s').im
  let X1 := (h1 s).im -ᵥ (h1 s').im
  have he : k s -ᵥ k s' = (2*rho/3) •ᵥ (X1 -ᵥ X0) := by
    rw [← recover_k s, ← recover_k s']
    apply Vec7.ext <;> simp only [X0,X1,Vec7.scale,Vec7.sub] <;> ring
  have hsum : Vec7.sq X0 + Vec7.sq X1 ≤ pairSq s s' := by
    unfold pairSq blockDiffSq
    dsimp only [X0,X1]
    linarith [Vec7.sq_nonneg (scalars (h0 s) -ᵥ scalars (h0 s')),Vec7.sq_nonneg (scalars (h1 s) -ᵥ scalars (h1 s'))]
  have hbd : Vec7.sq (X1 -ᵥ X0) ≤ 2*(Vec7.sq X0+Vec7.sq X1) := by
    have hh : Vec7.sq (X1 -ᵥ X0)+Vec7.sq (X1 +ᵥ X0)=2*(Vec7.sq X0+Vec7.sq X1) := by
      simp only [Vec7.sq,Vec7.sub,Vec7.add] <;> ring
    linarith [Vec7.sq_nonneg (X1 +ᵥ X0)]
  apply le_of_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _))
  rw [length_sq,he,sq_scale,show (2*rho/3)^2 = 4/3 by linear_combination (4/9:ℝ)*rho_sq]
  change (4/3 : ℝ) * Vec7.sq (X1 -ᵥ X0) ≤ (2 * pairDist s s')^2
  rw [mul_pow, pairDist_sq]
  linarith only [hsum,hbd,pairSq_nonneg s s']

/-- Equation (2.10), and the useful weaker bound |p|² ≤ 4A. -/
theorem pq_bound (s : State) (hs : IsUnitSource s) : Vec7.sq (p s) ≤ 4*A s := by
  have he : Vec7.sq (p s)+Vec7.sq (q s)=4*A s*(Vec7.sq s.u+Vec7.sq s.v) := by
    simp only [p,q,A,Vec7.sq,Vec7.scale,Vec7.add,Vec7.sub] <;> ring
  change A s + Vec7.sq s.u + Vec7.sq s.v = 1 at hs
  have hU : Vec7.sq s.u + Vec7.sq s.v ≤ 1 := by linarith [A_nonneg s]
  have hm := mul_nonneg (A_nonneg s) (sub_nonneg.mpr hU)
  nlinarith only [he,hm,Vec7.sq_nonneg (q s)]

/-- Bound on the change of p using the skew diameter identity, the key to (4.7). -/
theorem p_bound_large (s s' : State) (hs' : IsUnitSource s')
    (hA : 0 < A s) (hA' : 0 < A s') :
    length (p s -ᵥ p s') ≤ pairDist s s' +
      (2*|A s-A s'| + length (k s -ᵥ k s'))/Real.sqrt (A s') := by
  let a := A s
  let a' := A s'
  let D := p s -ᵥ p s'
  let X := (h0 s).im -ᵥ (h0 s').im
  let dk := k s -ᵥ k s'
  let Y := ((a-a')/a') •ᵥ p s'
  let R := X -ᵥ ((1/(2*a')) •ᵥ Vec7.cross dk (p s'))
  have ha' : a' ≠ 0 := ne_of_gt hA'
  have e0 := cross_k_p s
  have e1 := cross_k_p s'
  have e : (2*a) •ᵥ D +ᵥ Vec7.cross (k s) (D -ᵥ Y) = (2*a) •ᵥ R := by
    rw [z_from_h0 s] at e0
    rw [z_from_h0 s'] at e1
    apply Vec7.ext
    · have h0c := congrArg Vec7.x1 e0
      have h1c := congrArg Vec7.x1 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x2 e0
      have h1c := congrArg Vec7.x2 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x3 e0
      have h1c := congrArg Vec7.x3 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x4 e0
      have h1c := congrArg Vec7.x4 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x5 e0
      have h1c := congrArg Vec7.x5 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x6 e0
      have h1c := congrArg Vec7.x6 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
    · have h0c := congrArg Vec7.x7 e0
      have h1c := congrArg Vec7.x7 e1
      simp only [Vec7.cross,Vec7.scale,Vec7.sub] at h0c h1c
      simp only [D,X,dk,Y,R,Vec7.scale,Vec7.add,Vec7.sub,Vec7.cross]
      dsimp only [a,a']
      linear_combination (norm := skip) h0c - (A s / A s') * h1c
      field_simp [ne_of_gt hA'] <;> ring
  have hD := skew_diameter (2*a) (mul_ne_zero (by norm_num) (ne_of_gt hA)) (k s) D R Y e
  have hsqrt : 0 < Real.sqrt a' := Real.sqrt_pos.2 hA'
  have hratio : Real.sqrt a' / a' = 1 / Real.sqrt a' := by
    apply (div_eq_div_iff ha' (ne_of_gt hsqrt)).2
    simpa [pow_two] using (Real.sq_sqrt hA'.le)
  have hp : length (p s') ≤ 2*Real.sqrt a' := by
    apply le_of_sq (mul_nonneg (by norm_num) hsqrt.le)
    rw [length_sq,show (2*Real.sqrt a')^2 = 4*a' by rw [mul_pow,Real.sq_sqrt hA'.le]; ring]
    exact pq_bound s' hs'
  have hY : length Y ≤ 2*|a-a'|/Real.sqrt a' := by
    dsimp only [Y]
    rw [length_scale, abs_div, abs_of_pos (show 0 < a' from hA')]
    calc
      _ ≤ (|a-a'|/a')*(2*Real.sqrt a') := mul_le_mul_of_nonneg_left hp (div_nonneg (abs_nonneg _) hA'.le)
      _ = (2*|a-a'|)*(Real.sqrt a'/a') := by ring
      _ = _ := by rw [hratio] <;> ring
  have hR : length R ≤ pairDist s s' + length dk / Real.sqrt a' := by
    dsimp only [R]
    calc
      _ ≤ length X + length ((1/(2*a')) •ᵥ Vec7.cross dk (p s')) := length_sub _ _
      _ = length X + (1/(2*a'))*length (Vec7.cross dk (p s')) := by
        rw [length_scale, abs_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hA'))]
      _ ≤ pairDist s s' + (1/(2*a'))*(length dk*(2*Real.sqrt a')) := by
        apply add_le_add (pair_components s s').2.2.1
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (by norm_num) hA'.le))
        exact (length_cross _ _).trans (mul_le_mul_of_nonneg_left hp (length_nonneg _))
      _ = pairDist s s' + length dk*(Real.sqrt a'/a') := by
        field_simp [ha'] <;> ring
      _ = _ := by rw [hratio] <;> ring
  change length D ≤ pairDist s s' + (2*|a-a'|+length dk)/Real.sqrt a'
  rw [add_div]
  linarith only [hD,hY,hR]

/-- The uniform square-root bound for the unobserved Fourier vector. -/
theorem p_bound_small_error (s s' : State) (hs : IsUnitSource s) (hs' : IsUnitSource s')
    (he : pairDist s s' ≤ 1) :
    length (p s -ᵥ p s') ≤ 7*Real.sqrt (pairDist s s') := by
  let E := pairDist s s'
  let L := Real.sqrt E
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = E := Real.sq_sqrt hE
  have hEL : E ≤ L := by
    apply le_of_sq hL
    rw [hL2]
    nlinarith only [mul_nonneg hE (sub_nonneg.mpr he)]
  have ha := (scalar_bounds s s').2.2.1
  change |A s - A s'| ≤ 2*E at ha
  have hk := k_bound s s'
  change length (k s -ᵥ k s') ≤ 2*E at hk
  by_cases hsmall : A s ≤ E ∨ A s' ≤ E
  · obtain ⟨hl,hu⟩ := abs_le.mp ha
    have hb : A s ≤ 3*E ∧ A s' ≤ 3*E := by
      rcases hsmall with h | h <;> constructor <;> linarith
    have hp : length (p s) ≤ (7/2)*L := by
      apply le_of_sq (mul_nonneg (by norm_num) hL)
      rw [length_sq]
      nlinarith only [pq_bound s hs,hb.1,hL2,hE]
    have hp' : length (p s') ≤ (7/2)*L := by
      apply le_of_sq (mul_nonneg (by norm_num) hL)
      rw [length_sq]
      nlinarith only [pq_bound s' hs',hb.2,hL2,hE]
    have h := length_sub (p s) (p s')
    change length (p s -ᵥ p s') ≤ 7*L
    linarith
  · push_neg at hsmall
    have hp := p_bound_large s s' hs' (lt_of_le_of_lt hE hsmall.1) (lt_of_le_of_lt hE hsmall.2)
    have hroot : 0 < Real.sqrt (A s') := Real.sqrt_pos.2 (lt_of_le_of_lt hE hsmall.2)
    have hlroot : L ≤ Real.sqrt (A s') := Real.sqrt_le_sqrt hsmall.2.le
    have hm : 6*E ≤ (6*L)*Real.sqrt (A s') := by
      have hm0 := mul_le_mul_of_nonneg_left hlroot hL
      nlinarith only [hm0,hL2]
    have hdiv : (2*|A s-A s'|+length (k s -ᵥ k s'))/Real.sqrt (A s') ≤ 6*L := by
      apply (div_le_iff₀ hroot).2
      linarith only [ha,hk,hm]
    change length (p s -ᵥ p s') ≤ 7*L
    linarith only [hp,hdiv,hEL]

/-- Reconstruction of the missing imaginary block, in difference form. -/
theorem missing_imaginary (s s' : State) :
    (h2 s).im -ᵥ (h2 s').im =
      ((h0 s).im -ᵥ (h0 s').im) -ᵥ ((3:ℝ) •ᵥ (p s -ᵥ p s')) -ᵥ
        ((rho/2) •ᵥ (k s -ᵥ k s')) := by
  apply Vec7.ext
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x1-(p s').x1)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x2-(p s').x2)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x3-(p s').x3)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x4-(p s').x4)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x5-(p s').x5)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x6-(p s').x6)/2)*rho_sq
  · simp only [h2,h0,block0,blockRot,fourier,k,Vec7.add,Vec7.sub,Vec7.scale]
    linear_combination (-((p s).x7-(p s').x7)/2)*rho_sq

/-- The Euclidean distance of two unit Hopf blocks is at most 2. -/
theorem block_unit_dist (b b' : Block) (h : blockSq b = 1) (h' : blockSq b' = 1) :
    blockDiffSq b b' ≤ 4 := by
  have he : blockDiffSq b b' + Vec7.sq (scalars b +ᵥ scalars b') + Vec7.sq (b.im +ᵥ b'.im) =
      2*(blockSq b+blockSq b') := by
    simp only [blockDiffSq,blockSq,scalars,two,Vec7.sq,Vec7.add,Vec7.sub] <;> ring
  linarith only [he,h,h',Vec7.sq_nonneg (scalars b +ᵥ scalars b'),Vec7.sq_nonneg (b.im +ᵥ b'.im)]

/-- Theorem 4.3 for blocks 0 and 1, with the original constant 30. -/
theorem holder_pair01 (s s' : State) (hs : IsUnitSource s) (hs' : IsUnitSource s') :
    tripleDist s s' ≤ 30*Real.sqrt (pairDist s s') := by
  let E := pairDist s s'
  let L := Real.sqrt E
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = E := Real.sq_sqrt hE
  by_cases he : E ≤ 1
  · have hEL : E ≤ L := by
      apply le_of_sq hL
      rw [hL2]
      nlinarith only [mul_nonneg hE (sub_nonneg.mpr he)]
    have hp := p_bound_small_error s s' hs hs' he
    have hk := k_bound s s'
    have hr0 : 0 ≤ rho := Real.sqrt_nonneg _
    have hr2 : rho ≤ 2 := le_of_sq (by norm_num) (by rw [rho_sq]; norm_num)
    have him : length ((h2 s).im -ᵥ (h2 s').im) ≤ 24*L := by
      rw [missing_imaginary]
      have h1 := length_sub (((h0 s).im -ᵥ (h0 s').im) -ᵥ ((3:ℝ) •ᵥ (p s -ᵥ p s'))) ((rho/2) •ᵥ (k s -ᵥ k s'))
      have h2 := length_sub ((h0 s).im -ᵥ (h0 s').im) ((3:ℝ) •ᵥ (p s -ᵥ p s'))
      rw [length_scale,abs_of_nonneg (div_nonneg hr0 (by norm_num))] at h1
      rw [length_scale,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at h2
      have hk2 : (rho/2)*length (k s -ᵥ k s') ≤ 2*E := by
        have ht := mul_le_mul_of_nonneg_right (show rho/2 ≤ 1 by linarith) (length_nonneg (k s -ᵥ k s'))
        nlinarith only [ht,hk]
      have hx := (pair_components s s').2.2.1
      linarith only [h1,h2,hk2,hx,hp,hEL]
    have hsc : length (scalars (h2 s) -ᵥ scalars (h2 s')) ≤ 3*L := by
      have h := (scalar_bounds s s').2.2.2
      linarith
    have hd0 := tripleDist_sq s s'
    have hd1 := pairDist_sq s s'
    have hd2 := length_sq ((h2 s).im -ᵥ (h2 s').im)
    have hd3 := length_sq (scalars (h2 s) -ᵥ scalars (h2 s'))
    have hsum : tripleDist s s'^2 = E^2 + length ((h2 s).im -ᵥ (h2 s').im)^2 + length (scalars (h2 s) -ᵥ scalars (h2 s'))^2 := by
      rw [hd0,hd2,hd3]
      change tripleSq s s' = pairDist s s'^2 + _ + _
      rw [hd1]
      unfold tripleSq blockDiffSq
      ring
    have hs0 : E^2 ≤ L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hEL) (add_nonneg hE hL)]
    have hs1 : length ((h2 s).im -ᵥ (h2 s').im)^2 ≤ (24*L)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr him) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hL) (length_nonneg ((h2 s).im -ᵥ (h2 s').im)))]
    have hs2 : length (scalars (h2 s) -ᵥ scalars (h2 s'))^2 ≤ (3*L)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsc) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hL) (length_nonneg (scalars (h2 s) -ᵥ scalars (h2 s'))))]
    change tripleDist s s' ≤ 30*L
    apply le_of_sq (mul_nonneg (by norm_num) hL)
    nlinarith only [hsum,hs0,hs1,hs2,sq_nonneg L]
  · have hU := hopf_unit s hs
    have hU' := hopf_unit s' hs'
    have h0 := block_unit_dist (h0 s) (h0 s') hU.1 hU'.1
    have h1 := block_unit_dist (h1 s) (h1 s') hU.2.1 hU'.2.1
    have h2 := block_unit_dist (h2 s) (h2 s') hU.2.2 hU'.2.2
    have hT : tripleSq s s' ≤ 12 := by unfold tripleSq pairSq; linarith
    change tripleDist s s' ≤ 30*L
    apply le_of_sq (mul_nonneg (by norm_num) hL)
    rw [tripleDist_sq]
    nlinarith only [hT,hL2,lt_of_not_ge he]

theorem psi_unit (s : State) (hs : IsUnitSource s) : IsUnitSource (psi s) := by
  change sourceSq (rotate rho s) = 1
  rw [rotate_norm rho rho_sq]
  exact hs

def pair12Dist (s s' : State) : ℝ := Real.sqrt (blockDiffSq (h1 s) (h1 s') + blockDiffSq (h2 s) (h2 s'))
def pair20Dist (s s' : State) : ℝ := Real.sqrt (blockDiffSq (h2 s) (h2 s') + blockDiffSq (h0 s) (h0 s'))

theorem tripleDist_psi (s s' : State) : tripleDist (psi s) (psi s') = tripleDist s s' := by
  unfold tripleDist tripleSq pairSq
  rw [h0_psi,h0_psi,h1_psi,h1_psi,h2_psi,h2_psi]
  congr 1 <;> ring

theorem holder_pair12 (s s' : State) (hs : IsUnitSource s) (hs' : IsUnitSource s') :
    tripleDist s s' ≤ 30*Real.sqrt (pair12Dist s s') := by
  have h := holder_pair01 (psi s) (psi s') (psi_unit s hs) (psi_unit s' hs')
  rw [tripleDist_psi] at h
  unfold pairDist pairSq at h
  rw [h0_psi,h0_psi,h1_psi,h1_psi] at h
  exact h

theorem holder_pair20 (s s' : State) (hs : IsUnitSource s) (hs' : IsUnitSource s') :
    tripleDist s s' ≤ 30*Real.sqrt (pair20Dist s s') := by
  have h := holder_pair12 (psi s) (psi s') (psi_unit s hs) (psi_unit s' hs')
  rw [tripleDist_psi] at h
  unfold pair12Dist at h
  rw [h1_psi,h1_psi,h2_psi,h2_psi] at h
  exact h

end
end Completion
end SedenionicHopf
