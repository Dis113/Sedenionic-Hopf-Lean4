import SedenionicHopf.Octonion

/-!
# The marked real Hopf observation system
v1.8: (2.7)–(2.10), (3.1), Theorem 4.1.
The map is implemented on all real coordinate vectors; source normalization is
needed for the sphere/fiber interpretations, not for pair-to-triple uniqueness.
-/

namespace SedenionicHopf
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 4096

@[ext] structure State where
  a : ℝ
  b : ℝ
  u : Vec7
  v : Vec7

@[ext] structure Fourier where
  c : ℝ
  t : ℝ
  d : ℝ
  xi : ℝ
  z : Vec7
  p : Vec7
  q : Vec7

@[ext] structure Block where
  re : ℝ
  im : Vec7
  height : ℝ

noncomputable def rho : ℝ := Real.sqrt 3

theorem rho_sq : rho ^ 2 = 3 := by
  unfold rho
  exact Real.sq_sqrt (by norm_num)

def A (s : State) : ℝ := s.a ^ 2 + s.b ^ 2

def c (s : State) : ℝ := 2 * s.a * s.b

def t (s : State) : ℝ := s.a ^ 2 - s.b ^ 2

def d (s : State) : ℝ := Vec7.sq s.u - Vec7.sq s.v

def xi (s : State) : ℝ := 2 * Vec7.dot s.u s.v

def z (s : State) : Vec7 := Vec7.scale (-2) (Vec7.cross s.u s.v)

def p (s : State) : Vec7 := Vec7.scale 2 (Vec7.sub (Vec7.scale s.b s.u) (Vec7.scale s.a s.v))

def q (s : State) : Vec7 := Vec7.scale 2 (Vec7.add (Vec7.scale s.a s.u) (Vec7.scale s.b s.v))

def fourier (s : State) : Fourier := ⟨c s, t s, d s, xi s, z s, p s, q s⟩

def sourceSq (s : State) : ℝ := A s + Vec7.sq s.u + Vec7.sq s.v

def IsUnitSource (s : State) : Prop := sourceSq s = 1

def negState (s : State) : State := ⟨-s.a, -s.b, Vec7.scale (-1) s.u, Vec7.scale (-1) s.v⟩

def block0 (f : Fourier) : Block := ⟨f.c + f.xi, Vec7.add f.z f.p, f.t + f.d⟩

def blockRot (r : ℝ) (f : Fourier) : Block :=
  ⟨f.c - f.xi / 2 + r * f.d / 2,
   Vec7.add (Vec7.sub f.z (Vec7.scale (1 / 2) f.p)) (Vec7.scale (r / 2) f.q),
   f.t - f.d / 2 - r * f.xi / 2⟩

def h0 (s : State) : Block := block0 (fourier s)
noncomputable def h1 (s : State) : Block := blockRot rho (fourier s)
noncomputable def h2 (s : State) : Block := blockRot (-rho) (fourier s)

noncomputable def F (s : State) : Block × Block × Block := (h0 s, h1 s, h2 s)

def rotate (r : ℝ) (s : State) : State :=
  ⟨s.a, s.b, Vec7.add (Vec7.scale (-1/2) s.u) (Vec7.scale (r/2) s.v),
   Vec7.add (Vec7.scale (-r/2) s.u) (Vec7.scale (-1/2) s.v)⟩

noncomputable def psi (s : State) : State := rotate rho s

/- Equations (2.2), (2.9) in actual coordinates: the Fourier expressions are
   the observations h, h∘ψ and h∘ψ², not a separately postulated map. -/
theorem h0_rotate (r : ℝ) (hr : r ^ 2 = 3) (s : State) :
    h0 (rotate r s) = blockRot r (fourier s) := by
  apply Block.ext
  · simp only [h0, block0, blockRot, fourier, c, xi, d, rotate, Vec7.dot, Vec7.sq, Vec7.add, Vec7.scale]
    linear_combination (-(s.u.x1 * s.v.x1 + s.u.x2 * s.v.x2 + s.u.x3 * s.v.x3 + s.u.x4 * s.v.x4 + s.u.x5 * s.v.x5 + s.u.x6 * s.v.x6 + s.u.x7 * s.v.x7) / 2) * hr
  · apply Vec7.ext
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-((s.u.x2 * s.v.x3 - s.u.x3 * s.v.x2) + (s.u.x4 * s.v.x5 - s.u.x5 * s.v.x4) - (s.u.x6 * s.v.x7 - s.u.x7 * s.v.x6)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-(-(s.u.x1 * s.v.x3 - s.u.x3 * s.v.x1) + (s.u.x4 * s.v.x6 - s.u.x6 * s.v.x4) + (s.u.x5 * s.v.x7 - s.u.x7 * s.v.x5)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-((s.u.x1 * s.v.x2 - s.u.x2 * s.v.x1) + (s.u.x4 * s.v.x7 - s.u.x7 * s.v.x4) - (s.u.x5 * s.v.x6 - s.u.x6 * s.v.x5)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-(-(s.u.x1 * s.v.x5 - s.u.x5 * s.v.x1) - (s.u.x2 * s.v.x6 - s.u.x6 * s.v.x2) - (s.u.x3 * s.v.x7 - s.u.x7 * s.v.x3)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-((s.u.x1 * s.v.x4 - s.u.x4 * s.v.x1) - (s.u.x2 * s.v.x7 - s.u.x7 * s.v.x2) + (s.u.x3 * s.v.x6 - s.u.x6 * s.v.x3)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-((s.u.x1 * s.v.x7 - s.u.x7 * s.v.x1) + (s.u.x2 * s.v.x4 - s.u.x4 * s.v.x2) - (s.u.x3 * s.v.x5 - s.u.x5 * s.v.x3)) / 2) * hr
    · simp only [h0, block0, blockRot, fourier, z, p, q, rotate, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale]
      linear_combination (-(-(s.u.x1 * s.v.x6 - s.u.x6 * s.v.x1) + (s.u.x2 * s.v.x5 - s.u.x5 * s.v.x2) + (s.u.x3 * s.v.x4 - s.u.x4 * s.v.x3)) / 2) * hr
  · simp only [h0, block0, blockRot, fourier, t, d, xi, rotate, Vec7.sq, Vec7.dot, Vec7.add, Vec7.scale]
    linear_combination (-(s.u.x1 ^ 2 - s.v.x1 ^ 2 + s.u.x2 ^ 2 - s.v.x2 ^ 2 + s.u.x3 ^ 2 - s.v.x3 ^ 2 + s.u.x4 ^ 2 - s.v.x4 ^ 2 + s.u.x5 ^ 2 - s.v.x5 ^ 2 + s.u.x6 ^ 2 - s.v.x6 ^ 2 + s.u.x7 ^ 2 - s.v.x7 ^ 2) / 4) * hr

theorem rotate_twice (r : ℝ) (hr : r ^ 2 = 3) (s : State) :
    rotate r (rotate r s) = rotate (-r) s := by
  apply State.ext
  · rfl
  · rfl
  · apply Vec7.ext
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x1 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x2 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x3 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x4 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x5 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x6 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.u.x7 / 4) * hr
  · apply Vec7.ext
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x1 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x2 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x3 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x4 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x5 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x6 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (-s.v.x7 / 4) * hr

theorem rotate_inverse (r : ℝ) (hr : r ^ 2 = 3) (s : State) :
    rotate (-r) (rotate r s) = s := by
  apply State.ext
  · rfl
  · rfl
  · apply Vec7.ext
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x1 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x2 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x3 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x4 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x5 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x6 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.u.x7 / 4) * hr
  · apply Vec7.ext
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x1 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x2 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x3 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x4 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x5 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x6 / 4) * hr
    · simp only [rotate, Vec7.add, Vec7.scale]
      linear_combination (s.v.x7 / 4) * hr

theorem h0_psi (s : State) : h0 (psi s) = h1 s := h0_rotate rho rho_sq s

theorem h0_psiInv (s : State) : h0 (rotate (-rho) s) = h2 s := by
  apply h0_rotate
  calc
    (-rho) ^ 2 = rho ^ 2 := by ring
    _ = 3 := rho_sq

theorem h1_psi (s : State) : h1 (psi s) = h2 s := by
  rw [← h0_psi (psi s)]
  change h0 (rotate rho (rotate rho s)) = h2 s
  rw [rotate_twice rho rho_sq, h0_psiInv]

theorem h2_psi (s : State) : h2 (psi s) = h0 s := by
  rw [← h0_psiInv (psi s)]
  change h0 (rotate (-rho) (rotate rho s)) = h0 s
  rw [rotate_inverse rho rho_sq]

theorem psi_order_three (s : State) : psi (psi (psi s)) = s := by
  change rotate rho (rotate rho (rotate rho s)) = s
  rw [rotate_twice rho rho_sq (rotate rho s), rotate_inverse rho rho_sq]

/- Normalization of the actual Hopf observations. -/
def blockSq (b : Block) : ℝ := b.re ^ 2 + Vec7.sq b.im + b.height ^ 2

theorem hopf_norm (s : State) : blockSq (h0 s) = sourceSq s ^ 2 := by
  simp only [blockSq, h0, block0, fourier, sourceSq, A, c, t, d, xi, z, p, q,
    Vec7.sq, Vec7.dot, Vec7.cross, Vec7.add, Vec7.sub, Vec7.scale] <;> ring

theorem rotate_norm (r : ℝ) (hr : r ^ 2 = 3) (s : State) :
    sourceSq (rotate r s) = sourceSq s := by
  simp only [sourceSq, A, Vec7.sq, rotate, Vec7.add, Vec7.scale]
  linear_combination ((s.u.x1 ^ 2 + s.u.x2 ^ 2 + s.u.x3 ^ 2 + s.u.x4 ^ 2 + s.u.x5 ^ 2 + s.u.x6 ^ 2 + s.u.x7 ^ 2 + s.v.x1 ^ 2 + s.v.x2 ^ 2 + s.v.x3 ^ 2 + s.v.x4 ^ 2 + s.v.x5 ^ 2 + s.v.x6 ^ 2 + s.v.x7 ^ 2) / 4) * hr

theorem hopf_unit (s : State) (hs : IsUnitSource s) :
    blockSq (h0 s) = 1 ∧ blockSq (h1 s) = 1 ∧ blockSq (h2 s) = 1 := by
  change sourceSq s = 1 at hs
  have hrneg : (-rho)^2 = 3 := by linear_combination rho_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [hopf_norm, hs]; norm_num
  · rw [← h0_psi]; change blockSq (h0 (rotate rho s)) = 1
    rw [hopf_norm, rotate_norm rho rho_sq, hs]; norm_num
  · rw [← h0_psiInv, hopf_norm, rotate_norm (-rho) hrneg, hs]; norm_num

theorem A_nonneg (s : State) : 0 ≤ A s := by unfold A; positivity

theorem scalar_zero (s : State) (h : A s = 0) : s.a = 0 ∧ s.b = 0 := by
  unfold A at h
  have ha : s.a * s.a = 0 := by nlinarith [(_root_.sq_nonneg s.b)]
  have hb : s.b * s.b = 0 := by nlinarith [(_root_.sq_nonneg s.a)]
  exact ⟨(mul_eq_zero.mp ha).elim id id, (mul_eq_zero.mp hb).elim id id⟩

theorem ct_identity (s : State) : (c s)^2 + (t s)^2 = (A s)^2 := by
  simp only [c, t, A] <;> ring

theorem eq_A_of_ct {s s' : State} (hc : c s = c s') (ht : t s = t s') : A s = A s' := by
  have hh : (A s)^2 = (A s')^2 := by rw [← ct_identity s, ← ct_identity s', hc, ht]
  have hf : (A s - A s') * (A s + A s') = 0 := by linear_combination hh
  rcases mul_eq_zero.mp hf with h | h <;> linarith [A_nonneg s, A_nonneg s']

theorem pq_zero (s : State) (h : A s = 0) : p s = Vec7.zero ∧ q s = Vec7.zero := by
  obtain ⟨ha,hb⟩ := scalar_zero s h
  constructor <;> simp [p, q, ha, hb, Vec7.scale, Vec7.add, Vec7.sub, Vec7.zero]

noncomputable def k (s : State) : Vec7 := Vec7.sub (q s) (Vec7.scale rho (p s))

/- Eq. (4.3): extract the vector k from the two imaginary observations. -/
theorem recover_k (s : State) :
    Vec7.scale (2 * rho / 3) (Vec7.sub (h1 s).im (h0 s).im) = k s := by
  apply Vec7.ext
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x1 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x2 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x3 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x4 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x5 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x6 / 3) * rho_sq
  · simp only [h1, h0, block0, blockRot, fourier, k, Vec7.add, Vec7.sub, Vec7.scale]
    linear_combination ((q s).x7 / 3) * rho_sq

theorem cross_k_p (s : State) : Vec7.cross (k s) (p s) = Vec7.scale (2 * A s) (z s) := by
  apply Vec7.ext <;> simp only [k, p, q, z, A, Vec7.add, Vec7.sub, Vec7.scale, Vec7.cross] <;> ring

theorem z_from_h0 (s : State) : z s = Vec7.sub (h0 s).im (p s) := by
  apply Vec7.ext <;> simp only [h0, block0, fourier, Vec7.sub, Vec7.add] <;> ring

theorem q_from_k (s : State) : q s = Vec7.add (k s) (Vec7.scale rho (p s)) := by
  apply Vec7.ext <;> simp only [k, Vec7.add, Vec7.sub, Vec7.scale] <;> ring

/- The exact two-block theorem (4.1), strengthened to equality of all
   Fourier data, valid even before imposing source normalization. -/
theorem pair01_fourier {s s' : State} (h₀ : h0 s = h0 s') (h₁ : h1 s = h1 s') :
    fourier s = fourier s' := by
  have hr0 := congrArg Block.re h₀
  have ht0 := congrArg Block.height h₀
  have hr1 := congrArg Block.re h₁
  have ht1 := congrArg Block.height h₁
  change c s + xi s = c s' + xi s' at hr0
  change t s + d s = t s' + d s' at ht0
  change c s - xi s / 2 + rho * d s / 2 = c s' - xi s' / 2 + rho * d s' / 2 at hr1
  change t s - d s / 2 - rho * xi s / 2 = t s' - d s' / 2 - rho * xi s' / 2 at ht1
  have hd : d s = d s' := by
    linear_combination (rho / 6) * (hr1 - hr0) - (1 / 2 : ℝ) * (ht1 - ht0) -
      ((d s - d s') / 12) * rho_sq
  have hx : xi s = xi s' := by
    linear_combination -(1 / 2 : ℝ) * (hr1 - hr0) - (rho / 6) * (ht1 - ht0) -
      ((xi s - xi s') / 12) * rho_sq
  have hc : c s = c s' := by linear_combination hr0 - hx
  have ht : t s = t s' := by linear_combination ht0 - hd
  have hA := eq_A_of_ct hc ht
  have hI0 := congrArg Block.im h₀
  have hI1 := congrArg Block.im h₁
  have hk : k s = k s' := by
    rw [← recover_k s, ← recover_k s', hI0, hI1]
  have hp : p s = p s' := by
    by_cases h : A s = 0
    · have h' : A s' = 0 := hA.symm.trans h
      rw [(pq_zero s h).1, (pq_zero s' h').1]
    · let D := Vec7.sub (p s) (p s')
      have he : Vec7.cross (k s) D = Vec7.scale (-2 * A s) D := by
        calc
          Vec7.cross (k s) D = Vec7.sub (Vec7.cross (k s) (p s)) (Vec7.cross (k s) (p s')) :=
            Vec7.cross_sub_right (k s) (p s) (p s')
          _ = Vec7.sub (Vec7.scale (2*A s) (z s)) (Vec7.scale (2*A s) (z s')) := by
            rw [cross_k_p s, hk, cross_k_p s', ← hA]
          _ = Vec7.scale (-2*A s) D := by
            rw [z_from_h0 s, z_from_h0 s', hI0]
            apply Vec7.ext <;> simp only [D, Vec7.sub, Vec7.scale] <;> ring
      have hh := Vec7.dot_cross_right (k s) D
      rw [he, Vec7.dot_scale_left, Vec7.dot_self] at hh
      have hz : Vec7.sq D = 0 := by
        rcases mul_eq_zero.mp hh with h0 | h0
        · exact (h (by linarith)).elim
        · exact h0
      exact Vec7.sub_eq_zero (Vec7.sq_eq_zero hz)
  have hq : q s = q s' := by rw [q_from_k s, q_from_k s', hk, hp]
  have hz : z s = z s' := by rw [z_from_h0 s, z_from_h0 s', hI0, hp]
  exact Fourier.ext hc ht hd hx hz hp hq

def SameTriple (s s' : State) : Prop := h0 s = h0 s' ∧ h1 s = h1 s' ∧ h2 s = h2 s'

theorem fourier_sameTriple {s s' : State} (h : fourier s = fourier s') : SameTriple s s' :=
  ⟨congrArg block0 h, congrArg (blockRot rho) h, congrArg (blockRot (-rho)) h⟩

theorem sameTriple_fourier {s s' : State} (h : SameTriple s s') : fourier s = fourier s' :=
  pair01_fourier h.1 h.2.1

theorem pair01_complete (s s' : State) :
    (h0 s = h0 s' ∧ h1 s = h1 s') ↔ SameTriple s s' := by
  constructor
  · rintro ⟨h0', h1'⟩
    exact fourier_sameTriple (pair01_fourier h0' h1')
  · intro h; exact ⟨h.1,h.2.1⟩

theorem pair12_complete (s s' : State) :
    (h1 s = h1 s' ∧ h2 s = h2 s') ↔ SameTriple s s' := by
  constructor
  · rintro ⟨h1',h2'⟩
    have hp : h0 (psi s) = h0 (psi s') ∧ h1 (psi s) = h1 (psi s') := by
      simp only [h0_psi, h1_psi]
      exact ⟨h1',h2'⟩
    have hh := (pair01_complete (psi s) (psi s')).mp hp
    have h0' := hh.2.2
    simp only [h2_psi] at h0'
    exact ⟨h0',h1',h2'⟩
  · intro h; exact h.2

theorem pair20_complete (s s' : State) :
    (h2 s = h2 s' ∧ h0 s = h0 s') ↔ SameTriple s s' := by
  constructor
  · rintro ⟨h2',h0'⟩
    have hp : h1 (psi s) = h1 (psi s') ∧ h2 (psi s) = h2 (psi s') := by
      simp only [h1_psi, h2_psi]
      exact ⟨h2',h0'⟩
    have hh := (pair12_complete (psi s) (psi s')).mp hp
    have h1' := hh.1
    simp only [h0_psi] at h1'
    exact ⟨h0',h1',h2'⟩
  · intro h; exact ⟨h.2.2,h.1⟩

/- Eq. (3.1), written without division. -/
theorem reconstruct_u (s : State) :
    Vec7.add (Vec7.scale s.b (p s)) (Vec7.scale s.a (q s)) = Vec7.scale (2*A s) s.u := by
  apply Vec7.ext <;> simp only [p, q, A, Vec7.add, Vec7.sub, Vec7.scale] <;> ring

theorem reconstruct_v (s : State) :
    Vec7.add (Vec7.scale (-s.a) (p s)) (Vec7.scale s.b (q s)) = Vec7.scale (2*A s) s.v := by
  apply Vec7.ext <;> simp only [p, q, A, Vec7.add, Vec7.sub, Vec7.scale] <;> ring

theorem fourier_neg (s : State) : fourier (negState s) = fourier s := by
  apply Fourier.ext
  · simp only [fourier, c, negState] <;> ring
  · simp only [fourier, t, negState] <;> ring
  · simp only [fourier, d, negState, Vec7.sq, Vec7.scale] <;> ring
  · simp only [fourier, xi, negState, Vec7.dot, Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [fourier, z, negState, Vec7.cross, Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [fourier, p, negState, Vec7.scale, Vec7.sub] <;> ring
  · apply Vec7.ext <;> simp only [fourier, q, negState, Vec7.scale, Vec7.add] <;> ring

theorem neg_involutive (s : State) : negState (negState s) = s := by
  apply State.ext
  · simp [negState]
  · simp [negState]
  · apply Vec7.ext <;> simp only [negState, Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [negState, Vec7.scale] <;> ring

private theorem eq_or_neg_of_square {a b : ℝ} (h : a^2 = b^2) : a = b ∨ a = -b := by
  have hf : (a-b)*(a+b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h0 | h0
  · left; linarith
  · right; linarith

private theorem scalar_common_sign (a b a' b' : ℝ)
    (ha : a^2 = a'^2) (hb : b^2 = b'^2) (hab : a*b = a'*b') :
    (a = a' ∧ b = b') ∨ (a = -a' ∧ b = -b') := by
  by_cases h0 : a' = 0
  · have h1 : a = 0 := by
      rw [h0] at ha
      have hh : a*a = 0 := by nlinarith
      exact (mul_eq_zero.mp hh).elim id id
    rcases eq_or_neg_of_square hb with h | h
    · left; exact ⟨h1.trans h0.symm,h⟩
    · right; exact ⟨by linarith,h⟩
  · rcases eq_or_neg_of_square ha with h | h
    · left
      refine ⟨h,?_⟩
      rw [h] at hab
      have hh : a'*(b-b') = 0 := by linear_combination hab
      rcases mul_eq_zero.mp hh with hh | hh
      · exact (h0 hh).elim
      · linarith
    · right
      refine ⟨h,?_⟩
      rw [h] at hab
      have hh : a'*(b+b') = 0 := by linear_combination -hab
      rcases mul_eq_zero.mp hh with hh | hh
      · exact (h0 hh).elim
      · linarith

private theorem eq_of_fourier_scalars {s s' : State}
    (hA : 0 < A s) (h : fourier s = fourier s') (ha : s.a = s'.a) (hb : s.b = s'.b) : s = s' := by
  have hp : p s = p s' := congrArg Fourier.p h
  have hq : q s = q s' := congrArg Fourier.q h
  have hAA : A s = A s' := by simp only [A, ha, hb]
  have hcoef : 2*A s ≠ 0 := by positivity
  have hu : Vec7.scale (2*A s) s.u = Vec7.scale (2*A s) s'.u := by
    rw [← reconstruct_u s, ha, hb, hp, hq, reconstruct_u s', ← hAA]
  have hv : Vec7.scale (2*A s) s.v = Vec7.scale (2*A s) s'.v := by
    rw [← reconstruct_v s, ha, hb, hp, hq, reconstruct_v s', ← hAA]
  exact State.ext ha hb (Vec7.scale_inj hcoef hu) (Vec7.scale_inj hcoef hv)

/-- The regular fiber of Theorem 3.1 is precisely the common antipodal pair. -/
theorem regular_fiber (s s' : State) (hA : 0 < A s) :
    SameTriple s s' ↔ (s = s' ∨ s = negState s') := by
  constructor
  · intro h
    have hf := sameTriple_fourier h
    have hc : c s = c s' := congrArg Fourier.c hf
    have ht : t s = t s' := congrArg Fourier.t hf
    have hAA := eq_A_of_ct hc ht
    have ha : s.a^2 = s'.a^2 := by
      unfold A at hAA; unfold t at ht; linear_combination (hAA + ht) / 2
    have hb : s.b^2 = s'.b^2 := by
      unfold A at hAA; unfold t at ht; linear_combination (hAA - ht) / 2
    have hab : s.a*s.b = s'.a*s'.b := by unfold c at hc; linear_combination hc / 2
    rcases scalar_common_sign s.a s.b s'.a s'.b ha hb hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; exact eq_of_fourier_scalars hA hf h1 h2
    · right
      apply eq_of_fourier_scalars hA (hf.trans (fourier_neg s').symm) h1 h2
  · rintro (h | h)
    · subst s'; exact ⟨rfl,rfl,rfl⟩
    · exact fourier_sameTriple ((congrArg fourier h).trans (fourier_neg s'))

/-- The observation tuple is exactly equivalent to the three scalar-block equalities. -/
theorem sameTriple_iff_F (s s' : State) : SameTriple s s' ↔ F s = F s' := by
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    simp only [F,h₀,h₁,h₂]
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h,
      congrArg (fun x => x.2.2) h⟩

/-- A single block does not suffice, even on the unit source sphere. -/
theorem single_block_not_complete : ∃ s s' : State,
    IsUnitSource s ∧ IsUnitSource s' ∧ h0 s = h0 s' ∧ ¬ SameTriple s s' := by
  let e : Vec7 := ⟨1,0,0,0,0,0,0⟩
  let s : State := ⟨1,0,Vec7.zero,Vec7.zero⟩
  let s' : State := ⟨0,0,e,Vec7.zero⟩
  refine ⟨s,s',?_,?_,?_,?_⟩
  · norm_num [s, IsUnitSource, sourceSq, A, Vec7.sq, Vec7.zero]
  · norm_num [s', e, IsUnitSource, sourceSq, A, Vec7.sq, Vec7.zero]
  · apply Block.ext
    · norm_num [s,s',e,h0,block0,fourier,c,xi,Vec7.dot,Vec7.zero]
    · apply Vec7.ext <;> norm_num [s,s',e,h0,block0,fourier,z,p,Vec7.cross,Vec7.scale,Vec7.sub,Vec7.add,Vec7.zero]
    · norm_num [s,s',e,h0,block0,fourier,t,d,Vec7.sq,Vec7.zero]
  · intro h
    have hh := congrArg Block.height h.2.1
    norm_num [s,s',e,h1,blockRot,fourier,t,d,xi,Vec7.sq,Vec7.dot,Vec7.zero] at hh

end
end SedenionicHopf
