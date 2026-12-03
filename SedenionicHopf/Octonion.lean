import Mathlib

/-!
# Concrete imaginary octonions in the Cayley–Dickson convention of v1.8

Coordinates e₁,...,e₇; e₁e₂=e₃, e₁e₄=e₅. No octonion or cross-product
identities are assumed: they are expanded as polynomial identities over ℝ.
-/

namespace SedenionicHopf
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 4096

@[ext] structure Vec7 where
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ
  x7 : ℝ

namespace Vec7

def zero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

def add (u v : Vec7) : Vec7 :=
  ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7⟩

def sub (u v : Vec7) : Vec7 :=
  ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4, u.x5 - v.x5, u.x6 - v.x6, u.x7 - v.x7⟩

def scale (a : ℝ) (u : Vec7) : Vec7 :=
  ⟨a * u.x1, a * u.x2, a * u.x3, a * u.x4, a * u.x5, a * u.x6, a * u.x7⟩

def dot (u v : Vec7) : ℝ :=
  u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

def sq (u : Vec7) : ℝ :=
  u.x1 ^ 2 + u.x2 ^ 2 + u.x3 ^ 2 + u.x4 ^ 2 + u.x5 ^ 2 + u.x6 ^ 2 + u.x7 ^ 2

def cross (u v : Vec7) : Vec7 :=
  ⟨(u.x2 * v.x3 - u.x3 * v.x2) + (u.x4 * v.x5 - u.x5 * v.x4) - (u.x6 * v.x7 - u.x7 * v.x6),
   -(u.x1 * v.x3 - u.x3 * v.x1) + (u.x4 * v.x6 - u.x6 * v.x4) + (u.x5 * v.x7 - u.x7 * v.x5),
   (u.x1 * v.x2 - u.x2 * v.x1) + (u.x4 * v.x7 - u.x7 * v.x4) - (u.x5 * v.x6 - u.x6 * v.x5),
   -(u.x1 * v.x5 - u.x5 * v.x1) - (u.x2 * v.x6 - u.x6 * v.x2) - (u.x3 * v.x7 - u.x7 * v.x3),
   (u.x1 * v.x4 - u.x4 * v.x1) - (u.x2 * v.x7 - u.x7 * v.x2) + (u.x3 * v.x6 - u.x6 * v.x3),
   (u.x1 * v.x7 - u.x7 * v.x1) + (u.x2 * v.x4 - u.x4 * v.x2) - (u.x3 * v.x5 - u.x5 * v.x3),
   -(u.x1 * v.x6 - u.x6 * v.x1) + (u.x2 * v.x5 - u.x5 * v.x2) + (u.x3 * v.x4 - u.x4 * v.x3)⟩

theorem sq_nonneg (u : Vec7) : 0 ≤ sq u := by
  unfold sq
  positivity

theorem sq_eq_zero {u : Vec7} (h : sq u = 0) : u = zero := by
  unfold sq at h
  apply Vec7.ext
  · change u.x1 = 0
    have hz : u.x1 * u.x1 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x6), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x2 = 0
    have hz : u.x2 * u.x2 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x6), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x3 = 0
    have hz : u.x3 * u.x3 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x6), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x4 = 0
    have hz : u.x4 * u.x4 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x6), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x5 = 0
    have hz : u.x5 * u.x5 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x6), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x6 = 0
    have hz : u.x6 * u.x6 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x7)]
    exact (mul_eq_zero.mp hz).elim id id
  · change u.x7 = 0
    have hz : u.x7 * u.x7 = 0 := by
      nlinarith [(_root_.sq_nonneg u.x1), (_root_.sq_nonneg u.x2), (_root_.sq_nonneg u.x3), (_root_.sq_nonneg u.x4), (_root_.sq_nonneg u.x5), (_root_.sq_nonneg u.x6)]
    exact (mul_eq_zero.mp hz).elim id id

theorem sq_zero : sq zero = 0 := by norm_num [sq, zero]

theorem sub_eq_zero {u v : Vec7} (h : sub u v = zero) : u = v := by
  apply Vec7.ext
  · have hx := congrArg Vec7.x1 h
    change u.x1 - v.x1 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x2 h
    change u.x2 - v.x2 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x3 h
    change u.x3 - v.x3 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x4 h
    change u.x4 - v.x4 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x5 h
    change u.x5 - v.x5 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x6 h
    change u.x6 - v.x6 = 0 at hx
    linarith
  · have hx := congrArg Vec7.x7 h
    change u.x7 - v.x7 = 0 at hx
    linarith

theorem scale_inj {a : ℝ} (ha : a ≠ 0) {u v : Vec7}
    (h : scale a u = scale a v) : u = v := by
  apply Vec7.ext
  · have hx := congrArg Vec7.x1 h
    change a * u.x1 = a * v.x1 at hx
    have hh : a * (u.x1 - v.x1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x2 h
    change a * u.x2 = a * v.x2 at hx
    have hh : a * (u.x2 - v.x2) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x3 h
    change a * u.x3 = a * v.x3 at hx
    have hh : a * (u.x3 - v.x3) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x4 h
    change a * u.x4 = a * v.x4 at hx
    have hh : a * (u.x4 - v.x4) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x5 h
    change a * u.x5 = a * v.x5 at hx
    have hh : a * (u.x5 - v.x5) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x6 h
    change a * u.x6 = a * v.x6 at hx
    have hh : a * (u.x6 - v.x6) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith
  · have hx := congrArg Vec7.x7 h
    change a * u.x7 = a * v.x7 at hx
    have hh : a * (u.x7 - v.x7) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hh with h0 | h0
    · exact (ha h0).elim
    · linarith

theorem solve_scale {a : ℝ} (ha : a ≠ 0) {u v : Vec7}
    (h : scale a u = v) : u = scale (1 / a) v := by
  rw [← h]
  apply Vec7.ext <;> simp only [scale] <;> field_simp [ha] <;> ring

theorem dot_self (u : Vec7) :
    dot u u = sq u := by
  simp only [dot, sq] <;> ring

theorem dot_zero_right (u : Vec7) :
    dot u zero = 0 := by
  simp only [dot, zero] <;> ring

theorem dot_zero_left (u : Vec7) :
    dot zero u = 0 := by
  simp only [dot, zero] <;> ring

theorem dot_scale_left (a : ℝ) (u v : Vec7) :
    dot (scale a u) v = a * dot u v := by
  simp only [dot, scale] <;> ring

theorem dot_scale_right (a : ℝ) (u v : Vec7) :
    dot u (scale a v) = a * dot u v := by
  simp only [dot, scale] <;> ring

theorem dot_sub_right (u v w : Vec7) :
    dot u (sub v w) = dot u v - dot u w := by
  simp only [dot, sub] <;> ring

theorem cross_self (u : Vec7) :
    cross u u = zero := by
  apply Vec7.ext <;> simp only [cross, zero] <;> ring

theorem cross_zero_left (u : Vec7) :
    cross zero u = zero := by
  apply Vec7.ext <;> simp only [cross, zero] <;> ring

theorem cross_zero_right (u : Vec7) :
    cross u zero = zero := by
  apply Vec7.ext <;> simp only [cross, zero] <;> ring

theorem cross_scale_right (a : ℝ) (u v : Vec7) :
    cross u (scale a v) = scale a (cross u v) := by
  apply Vec7.ext <;> simp only [cross, scale] <;> ring

theorem cross_sub_right (u v w : Vec7) :
    cross u (sub v w) = sub (cross u v) (cross u w) := by
  apply Vec7.ext <;> simp only [cross, sub] <;> ring

theorem dot_cross_right (u v : Vec7) :
    dot (cross u v) v = 0 := by
  simp only [dot, cross] <;> ring

theorem dot_cross_left (u v : Vec7) :
    dot u (cross u v) = 0 := by
  simp only [dot, cross] <;> ring

theorem cross_norm (u v : Vec7) :
    sq (cross u v) = sq u * sq v - (dot u v)^2 := by
  simp only [sq, cross, dot] <;> ring

theorem cross_double (u v : Vec7) :
    cross u (cross u v) = sub (scale (dot u v) u) (scale (sq u) v) := by
  apply Vec7.ext <;> simp only [cross, dot, sq, sub, scale] <;> ring

end Vec7
end
end SedenionicHopf
