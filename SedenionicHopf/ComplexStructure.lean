import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# An orthogonal complex structure and the manuscript's Hermitian convention

The form below is linear in its first complex argument. On ordinary
complex Euclidean space it is exactly `sum j, z j * conj (w j)`, while
Mathlib's complex inner product is conjugate-linear in its first argument.
The real inner product and Euclidean norm are the existing ones on `V`.
-/

namespace SedenionicHopf

/-- An orthogonal real-linear map whose square is minus the identity. -/
structure ComplexStructure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  J : V ≃ₗᵢ[ℝ] V
  J_sq : ∀ x, J (J x) = -x

namespace ComplexStructure

open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem norm_J (cs : ComplexStructure V) (x : V) : ‖cs.J x‖ = ‖x‖ :=
  cs.J.norm_map x

@[simp] theorem inner_J_J (cs : ComplexStructure V) (x y : V) :
    ⟪cs.J x, cs.J y⟫ = ⟪x, y⟫ := cs.J.inner_map_map x y

theorem inner_J_left (cs : ComplexStructure V) (x y : V) :
    ⟪cs.J x, y⟫ = -⟪x, cs.J y⟫ := by
  have h := cs.J.inner_map_map x (cs.J y)
  rw [cs.J_sq, inner_neg_right] at h
  linarith

theorem inner_J_right (cs : ComplexStructure V) (x y : V) :
    ⟪x, cs.J y⟫ = -⟪cs.J x, y⟫ := by
  rw [inner_J_left]
  ring

@[simp] theorem inner_self_J (cs : ComplexStructure V) (x : V) :
    ⟪x, cs.J x⟫ = 0 := by
  have h := cs.inner_J_left x x
  linarith [real_inner_comm x (cs.J x)]

/-- The Hermitian form in the source convention, linear in the first
complex argument and conjugate-linear in the second. -/
def hermitian (cs : ComplexStructure V) (x w : V) : ℂ :=
  (⟪x, w⟫ : ℂ) + Complex.I * (⟪x, cs.J w⟫ : ℂ)

@[simp] theorem hermitian_re (cs : ComplexStructure V) (x w : V) :
    (cs.hermitian x w).re = ⟪x, w⟫ := by simp [hermitian]

@[simp] theorem hermitian_im (cs : ComplexStructure V) (x w : V) :
    (cs.hermitian x w).im = ⟪x, cs.J w⟫ := by simp [hermitian]

@[simp] theorem hermitian_zero_left (cs : ComplexStructure V) (w : V) :
    cs.hermitian 0 w = 0 := by simp [hermitian]

@[simp] theorem hermitian_zero_right (cs : ComplexStructure V) (x : V) :
    cs.hermitian x 0 = 0 := by simp [hermitian]

theorem hermitian_add_left (cs : ComplexStructure V) (x y w : V) :
    cs.hermitian (x + y) w = cs.hermitian x w + cs.hermitian y w := by
  simp only [hermitian, inner_add_left, Complex.ofReal_add]
  ring

theorem hermitian_add_right (cs : ComplexStructure V) (x w y : V) :
    cs.hermitian x (w + y) = cs.hermitian x w + cs.hermitian x y := by
  simp only [hermitian, map_add, inner_add_right, Complex.ofReal_add]
  ring

theorem hermitian_sub_left (cs : ComplexStructure V) (x y w : V) :
    cs.hermitian (x - y) w = cs.hermitian x w - cs.hermitian y w := by
  simp only [hermitian, inner_sub_left, Complex.ofReal_sub]
  ring

theorem hermitian_sub_right (cs : ComplexStructure V) (x w y : V) :
    cs.hermitian x (w - y) = cs.hermitian x w - cs.hermitian x y := by
  simp only [hermitian, map_sub, inner_sub_right, Complex.ofReal_sub]
  ring

theorem hermitian_smul_left (cs : ComplexStructure V) (r : ℝ) (x w : V) :
    cs.hermitian (r • x) w = (r : ℂ) * cs.hermitian x w := by
  simp only [hermitian, real_inner_smul_left, Complex.ofReal_mul]
  ring

theorem hermitian_smul_right (cs : ComplexStructure V) (r : ℝ) (x w : V) :
    cs.hermitian x (r • w) = (r : ℂ) * cs.hermitian x w := by
  simp only [hermitian, map_smul, real_inner_smul_right, Complex.ofReal_mul]
  ring

theorem hermitian_conj_symm (cs : ComplexStructure V) (x w : V) :
    conj (cs.hermitian x w) = cs.hermitian w x := by
  apply Complex.ext
  · simp [real_inner_comm]
  · simp only [Complex.conj_im, hermitian_im]
    calc
      _ = ⟪cs.J x, w⟫ := (cs.inner_J_left x w).symm
      _ = _ := real_inner_comm _ _

@[simp] theorem hermitian_self (cs : ComplexStructure V) (x : V) :
    cs.hermitian x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [hermitian, real_inner_self_eq_norm_sq]

theorem hermitian_J_left (cs : ComplexStructure V) (x w : V) :
    cs.hermitian (cs.J x) w = Complex.I * cs.hermitian x w := by
  apply Complex.ext <;> simp [hermitian, cs.inner_J_left, cs.inner_J_J, cs.J_sq]

theorem hermitian_J_right (cs : ComplexStructure V) (x w : V) :
    cs.hermitian x (cs.J w) = -Complex.I * cs.hermitian x w := by
  apply Complex.ext <;> simp [hermitian, cs.J_sq]

theorem hermitian_re_le (cs : ComplexStructure V) (x w : V) :
    (cs.hermitian x w).re ≤ ‖x‖ * ‖w‖ := by
  rw [hermitian_re]
  exact real_inner_le_norm x w

theorem continuous_hermitian (cs : ComplexStructure V) :
    Continuous (fun p : V × V => cs.hermitian p.1 p.2) := by
  exact (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.inner (cs.J.continuous.comp continuous_snd))))

/-- Multiplication by `i`, using compatible real and complex scalar actions. -/
def ofComplex (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [InnerProductSpace ℂ W] [SMulCommClass ℂ ℝ W] : ComplexStructure W where
  J :=
    { toFun := fun x => Complex.I • x
      invFun := fun x => -Complex.I • x
      left_inv := by intro x; simp [smul_smul]
      right_inv := by intro x; simp [smul_smul]
      map_add' := by intro x y; exact smul_add _ _ _
      map_smul' := by intro r x; exact smul_comm _ _ _
      norm_map' := by
        intro x
        change ‖Complex.I • x‖ = ‖x‖
        rw [norm_smul, Complex.norm_I, one_mul] }
  J_sq := by intro x; simp [smul_smul]

@[simp] theorem ofComplex_J_apply (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [InnerProductSpace ℂ W] [SMulCommClass ℂ ℝ W]
    (x : W) : (ofComplex W).J x = Complex.I • x := rfl

/-- The ordinary complex structure on the source `ℂⁿ`, with its existing
Euclidean norm and real inner product. -/
def canonical (n : ℕ) : ComplexStructure (EuclideanSpace ℂ (Fin n)) := ofComplex _

@[simp] theorem canonical_J_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    (canonical n).J x = Complex.I • x := rfl

/-- Agreement with the literal coordinate convention of the manuscript. -/
theorem hermitian_eq_sum {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    (canonical n).hermitian z w = ∑ j, z j * conj (w j) := by
  apply Complex.ext
  · simp only [hermitian_re, PiLp.inner_apply, Complex.inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hermitian_im, canonical_J_apply, PiLp.inner_apply, Complex.inner,
      PiLp.smul_apply, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring

end
end ComplexStructure
end SedenionicHopf
