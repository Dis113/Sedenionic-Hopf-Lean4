import SedenionicHopf.Core

/-!
# Exact scalar polynomial identities used in the regular pair bound

v1.8 equations (7.18), (7.21). This file supplies the algebraic identities
and their nonnegativity certificate, not the spectral reduction that produces
these coefficients from the original 16 by 16 witness.
-/
namespace SedenionicHopf
namespace PairPolynomial
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def m1 (a l1 : ℝ) : ℝ := 1 - 3/2*(a+l1)
def m2 (a l2 : ℝ) : ℝ := 1 - 3/2*(a+l2)
def m3 (a : ℝ) : ℝ := 1 - 3/2*a
def k1sq (l1 x : ℝ) : ℝ := l1*x
def k2sq (l2 y : ℝ) : ℝ := l2*y
def k3sq (l1 l2 : ℝ) : ℝ := 3/4*l1*l2
def Tstar (l1 l2 x y : ℝ) : ℝ := l1*y + l2*x
def qstar (a : ℝ) : ℝ := 1 - 3*a^2/4

def e1 (a l1 l2 x y : ℝ) : ℝ :=
  (m1 a l1)^2 + (m2 a l2)^2 + (m3 a)^2 + 2*(k1sq l1 x + k2sq l2 y + k3sq l1 l2)

def e2 (a l1 l2 x y : ℝ) : ℝ :=
  (m1 a l1)^2*(m2 a l2)^2 + (m1 a l1)^2*(m3 a)^2 + (m2 a l2)^2*(m3 a)^2 +
  (k1sq l1 x + k2sq l2 y + k3sq l1 l2)^2 +
  2*((m2 a l2 * m3 a + (m1 a l1)^2)*k1sq l1 x +
     (m1 a l1 * m3 a + (m2 a l2)^2)*k2sq l2 y +
     (m1 a l1 * m2 a l2 + (m3 a)^2)*k3sq l1 l2)

def e3 (a l1 l2 x y : ℝ) : ℝ :=
  (m1 a l1 * m2 a l2 * m3 a + m1 a l1*k1sq l1 x +
    m2 a l2*k2sq l2 y + m3 a*k3sq l1 l2)^2

def E1 (a l1 l2 x y : ℝ) : ℝ := 3*qstar a - e1 a l1 l2 x y
def E2 (a l1 l2 x y : ℝ) : ℝ := 3*(qstar a)^2 - 2*qstar a*e1 a l1 l2 x y + e2 a l1 l2 x y
def E3 (a l1 l2 x y : ℝ) : ℝ := (qstar a)^3 - (qstar a)^2*e1 a l1 l2 x y + qstar a*e2 a l1 l2 x y - e3 a l1 l2 x y

theorem eq721 (a l1 l2 x y : ℝ) (hl : l1+l2 = 1-a) (hx : x+y = 3*a) :
    let L := 1-a
    let D := l1*l2
    let T := Tstar l1 l2 x y
    4*E1 a l1 l2 x y = 6*a*L + 8*T + 3*L^2 + 12*D ∧
    4*E2 a l1 l2 x y = -9*a^2*D + 12*a*T*L + 4*T^2 + 6*T*L^2 + 12*T*D + 36*D^2 ∧
    (4/3)*E3 a l1 l2 x y = (2*a*L+L^2)*T^2 - 3*a^2*D*T - 9*a^2*D^2 := by
  dsimp only
  have hl' : l2 = 1-a-l1 := by linarith
  have hx' : y = 3*a-x := by linarith
  rw [hl', hx']
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [E1,E2,E3,e1,e2,e3,m1,m2,m3,k1sq,k2sq,k3sq,qstar,Tstar] <;> ring

theorem TL_bound (a l1 l2 x y : ℝ) (hl : l1+l2=1-a) (hx : x+y=3*a)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) :
    3*a*(l1*l2) ≤ Tstar l1 l2 x y * (1-a) := by
  have h : Tstar l1 l2 x y * (1-a) - 3*a*(l1*l2) = l1^2*y+l2^2*x := by
    unfold Tstar
    linear_combination -(l1*y+l2*x)*hl + (l1*l2)*hx
  have hn : 0 ≤ l1^2*y+l2^2*x := by positivity
  linarith

/-- Nonnegativity of the three right-hand sides in (7.21). -/
theorem shifted_nonnegative (a L D T : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hTL : 3*a*D ≤ T*L) :
    0 ≤ 6*a*L + 8*T + 3*L^2 + 12*D ∧
    0 ≤ -9*a^2*D + 12*a*T*L + 4*T^2 + 6*T*L^2 + 12*T*D + 36*D^2 ∧
    0 ≤ (2*a*L+L^2)*T^2 - 3*a^2*D*T - 9*a^2*D^2 := by
  refine ⟨?_, ?_, ?_⟩
  · positivity
  · have h1 := mul_le_mul_of_nonneg_left hTL ha
    have h2 : 0 ≤ a^2*D := by positivity
    have h3 : 0 ≤ T^2 := by positivity
    have h4 : 0 ≤ T*L^2 := by positivity
    have h5 : 0 ≤ T*D := by positivity
    have h6 : 0 ≤ D^2 := by positivity
    nlinarith only [h1,h2,h3,h4,h5,h6]
  · have h1 := mul_le_mul_of_nonneg_left hTL (mul_nonneg ha hT)
    have hp : 0 ≤ T*L+3*a*D := by positivity
    have h2 := mul_nonneg (sub_nonneg.mpr hTL) hp
    have h3 : 0 ≤ a^2*D*T := by positivity
    nlinarith only [h1,h2,h3]

end
end PairPolynomial
end SedenionicHopf
