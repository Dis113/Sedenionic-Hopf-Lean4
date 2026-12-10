import SedenionicHopf.WirtingerCovector

/-!
# Mixed complex Hessians from actual real derivatives

The mixed Hessian is the explicit polarization of the real second
Fréchet derivative. It is identified with the actual antiholomorphic
derivative of the complex covector along every affine complex line.
-/

namespace SedenionicHopf.MixedComplexHessian

open Complex Metric Set
open scoped ComplexConjugate
open WirtingerCovector

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The literal mixed complex Hessian of a real potential. The first
direction is antiholomorphic and the second direction is holomorphic. -/
def mixedHessian (v : V → ℝ) (x u w : V) : ℂ :=
  (((fderiv ℝ (fderiv ℝ v) x u w +
      fderiv ℝ (fderiv ℝ v) x (I • u) (I • w) : ℝ) : ℂ) +
    I * ((fderiv ℝ (fderiv ℝ v) x (I • u) w -
      fderiv ℝ (fderiv ℝ v) x u (I • w) : ℝ) : ℂ)) / 4

/-- Differentiate the actual complex covector as a real Banach-valued map. -/
theorem fderiv_covector_apply {v : V → ℝ} {x : V}
    (hv : ContDiffAt ℝ 2 v x) (u w : V) :
    fderiv ℝ (covector v) x u w =
      ((fderiv ℝ (fderiv ℝ v) x u w : ℂ) -
        I * (fderiv ℝ (fderiv ℝ v) x u (I • w) : ℂ)) / 2 := by
  rw [(hasFDerivAt_covector hv).fderiv]
  exact wirtingerLinear_apply _ _

/-- The real chain rule along an affine complex line, evaluated on actual
directions rather than an assumed coordinate derivative. -/
theorem fderiv_covector_affine_line_apply {v : V → ℝ} {x u : V} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v (x + z • u)) (a : ℂ) (w : V) :
    fderiv ℝ (fun ζ : ℂ => covector v (x + ζ • u)) z a w =
      wirtingerLinear (fderiv ℝ (fderiv ℝ v) (x + z • u) (a • u)) w := by
  have hline : HasDerivAt (fun ζ : ℂ => x + ζ • u) u z := by
    simpa using ((hasDerivAt_id z).smul_const u).const_add x
  have hd := (hasFDerivAt_covector hv).comp z (hline.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (covector v ∘ (fun ζ : ℂ => x + ζ • u)) z a w = _
  rw [hd.fderiv]
  simp

/-- The mixed Hessian is the actual antiholomorphic line derivative of
the covector field; this is the input required by Cauchy--Pompeiu. -/
theorem barDerivative_affine_line_covector_apply {v : V → ℝ} {x u : V} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v (x + z • u)) (w : V) :
    CauchyProjectionError.barDerivative
      (fun ζ : ℂ => covector v (x + ζ • u)) z w =
        mixedHessian v (x + z • u) u w := by
  simp only [CauchyProjectionError.barDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply]
  rw [fderiv_covector_affine_line_apply hv 1 w,
    fderiv_covector_affine_line_apply hv I w]
  simp only [one_smul, wirtingerLinear_apply, smul_eq_mul, mixedHessian,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- A bound on the actual mixed Hessian controls the Banach-valued
antiholomorphic derivative of the covector on each affine line. -/
theorem norm_barDerivative_affine_line_covector_le {v : V → ℝ} {x u : V} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v (x + z • u)) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ w : V, ‖mixedHessian v (x + z • u) u w‖ ≤ M * ‖w‖) :
    ‖CauchyProjectionError.barDerivative
      (fun ζ : ℂ => covector v (x + ζ • u)) z‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro w
  rw [barDerivative_affine_line_covector_apply hv w]
  exact hH w

omit [IsScalarTower ℝ ℂ V] in
/-- Symmetry of the actual real Hessian gives Hermitian symmetry. -/
theorem mixedHessian_conj_symm {v : V → ℝ} {x : V}
    (hv : ContDiffAt ℝ 2 v x) (u w : V) :
    mixedHessian v x u w = conj (mixedHessian v x w u) := by
  have hsym := hv.isSymmSndFDerivAt (by norm_num)
  unfold mixedHessian
  rw [hsym w u, hsym (I • w) (I • u), hsym (I • w) u, hsym w (I • u)]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq] <;> ring

end
end SedenionicHopf.MixedComplexHessian
