import SedenionicHopf.Gaps
import SedenionicHopf.PairPolynomial

/-! Determinants of the *reduced* real spectral blocks in Section 7.
These are identities for actual Mathlib matrices. The unitary/orthogonal
reduction of the full 16×16 witness to these blocks is not assumed as an axiom
and is not proved in this module. -/
namespace SedenionicHopf
namespace SpectralBlocks
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

open Matrix

/-- The two 3×3 matrices from (7.4). -/
def M1 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1+a^2,a*b,a*c; a*b,2-a^2,0; a*c,0,2-a^2]

def M2 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1+a^2,a*c,-a*b; a*c,a^2+2*c^2,2*b*c; -a*b,2*b*c,a^2+2*b^2]

def cubic (A r x : ℝ) : ℝ := (x-2+A)*(x^2-(1+2*A)*x+2*A^2)-2*A*r^2

/-- The first block has the three advertised factors. -/
theorem M1_det (a b c x : ℝ) (h : a^2+b^2+c^2=1) :
    Matrix.det (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M1 a b c) =
      (x-2)*(x-1)*(x-2+a^2) := by
  rw [Matrix.det_fin_three]
  simp [M1,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  linear_combination (-a^2*(a^2+x-2))*h

/-- The cubic (7.1) is the determinant of M2 in (7.4). -/
theorem M2_det (a b c x : ℝ) (h : a^2+b^2+c^2=1) :
    Matrix.det (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M2 a b c) = cubic (a^2) (b^2-c^2) x := by
  rw [Matrix.det_fin_three]
  simp [M2,cubic,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  linear_combination (-3*a^4+2*a^2*b^2+2*a^2*c^2+3*a^2*x-2*x^2+2*x)*h

/-- The cubic at the balanced imaginary Gram matrix. -/
theorem cubic_balanced (A x : ℝ) : cubic A 0 x = (x-2+A)*(x^2-(1+2*A)*x+2*A^2) := by
  unfold cubic; ring

/-- The cubic at the collinear imaginary Gram matrix. -/
theorem cubic_collinear (A x : ℝ) : cubic A (1-A) x = (x-A)*(x-1)*(x-2) := by
  unfold cubic; ring

/-- Four-dimensional half-sum of involutions on the critical real/axis block,
    as displayed on p. 27. The entries include the factor 1/4. -/
def criticalH (r z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r/4,rho*r/4,rho*z/4,-z/4;
    rho*r/4,-r/4,z/4,rho*z/4;
    rho*z/4,z/4,r,0;
    -z/4,rho*z/4,0,-r]

/-- Explicit Laplace expansion, used to make the determinant calculation
    independent of any numerical diagonalization. -/
theorem det_four (M : Matrix (Fin 4) (Fin 4) ℝ) : M.det =
    M 0 0*(M 1 1*M 2 2*M 3 3 + M 1 2*M 2 3*M 3 1 + M 1 3*M 2 1*M 3 2 -
      M 1 3*M 2 2*M 3 1 - M 1 2*M 2 1*M 3 3 - M 1 1*M 2 3*M 3 2) -
    M 0 1*(M 1 0*M 2 2*M 3 3 + M 1 2*M 2 3*M 3 0 + M 1 3*M 2 0*M 3 2 -
      M 1 3*M 2 2*M 3 0 - M 1 2*M 2 0*M 3 3 - M 1 0*M 2 3*M 3 2) +
    M 0 2*(M 1 0*M 2 1*M 3 3 + M 1 1*M 2 3*M 3 0 + M 1 3*M 2 0*M 3 1 -
      M 1 3*M 2 1*M 3 0 - M 1 1*M 2 0*M 3 3 - M 1 0*M 2 3*M 3 1) -
    M 0 3*(M 1 0*M 2 1*M 3 2 + M 1 1*M 2 2*M 3 0 + M 1 2*M 2 0*M 3 1 -
      M 1 2*M 2 1*M 3 0 - M 1 1*M 2 0*M 3 2 - M 1 0*M 2 2*M 3 1) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  -- Closed Fin-index computations, using the exact order of det_fin_three.
  change ((-1:ℝ)^0 * M 0 0 * (M 1 1*M 2 2*M 3 3 - M 1 1*M 2 3*M 3 2 - M 1 2*M 2 1*M 3 3 + M 1 2*M 2 3*M 3 1 + M 1 3*M 2 1*M 3 2 - M 1 3*M 2 2*M 3 1)) + (((-1:ℝ)^1 * M 0 1 * (M 1 0*M 2 2*M 3 3 - M 1 0*M 2 3*M 3 2 - M 1 2*M 2 0*M 3 3 + M 1 2*M 2 3*M 3 0 + M 1 3*M 2 0*M 3 2 - M 1 3*M 2 2*M 3 0)) + (((-1:ℝ)^2 * M 0 2 * (M 1 0*M 2 1*M 3 3 - M 1 0*M 2 3*M 3 1 - M 1 1*M 2 0*M 3 3 + M 1 1*M 2 3*M 3 0 + M 1 3*M 2 0*M 3 1 - M 1 3*M 2 1*M 3 0)) + (((-1:ℝ)^3 * M 0 3 * (M 1 0*M 2 1*M 3 2 - M 1 0*M 2 2*M 3 1 - M 1 1*M 2 0*M 3 2 + M 1 1*M 2 2*M 3 0 + M 1 2*M 2 0*M 3 1 - M 1 2*M 2 1*M 3 0)) + 0))) = _
  ring

/-- The characteristic determinant on the critical real/axis block. -/
theorem criticalH_det (r z x : ℝ) (h : r^2+z^2=1) :
    Matrix.det (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - criticalH r z) =
      (4*x^2-6*r*x+3*r^2-1)*(4*x^2+6*r*x+3*r^2-1)/16 := by
  rw [det_four]
  simp [criticalH,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  linear_combination ((rho^2*z^4+16*r^4-16*r^2*x^2-24*r^2*z^2-32*x^2*z^2+5*z^4)/256)*rho_sq -
    ((5*r^2+8*x^2-z^2-1)/16)*h

/-- Explicit roots of the two quadratics in the critical determinant. -/
def aplus (r : ℝ) : ℝ := (3*r+Real.sqrt (4-3*r^2))/4
def aminus (r : ℝ) : ℝ := (3*r-Real.sqrt (4-3*r^2))/4

theorem criticalH_root_factor (r z x : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : r^2+z^2=1) :
    Matrix.det (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - criticalH r z) =
      (x-aplus r)*(x+aplus r)*(x-aminus r)*(x+aminus r) := by
  rw [criticalH_det r z x h]
  have hs : 0 ≤ 4-3*r^2 := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1),hr1]
  have he := Real.sq_sqrt hs
  have hf1 : 4*x^2-6*r*x+3*r^2-1 = 4*(x-aplus r)*(x-aminus r) := by
    unfold aplus aminus
    linear_combination (1/4:ℝ)*he
  have hf2 : 4*x^2+6*r*x+3*r^2-1 = 4*(x+aplus r)*(x+aminus r) := by
    unfold aplus aminus
    linear_combination (1/4:ℝ)*he
  rw [hf1,hf2]
  ring

/-- Algebraic last step of the PSD certificate in the proof of Theorem 7.8.
    Any negative eigenvalue would supply a positive root of this polynomial. -/
theorem positive_shifted_polynomial (E1 E2 E3 t : ℝ)
    (h1 : 0 ≤ E1) (h2 : 0 ≤ E2) (h3 : 0 ≤ E3) (ht : 0 < t) :
    0 < t^3+E1*t^2+E2*t+E3 := by
  have h4 := pow_pos ht 3
  have h5 := mul_nonneg h1 (sq_nonneg t)
  have h6 := mul_nonneg h2 ht.le
  linarith

end
end SpectralBlocks
end SedenionicHopf
