import SedenionicHopf.GaussianCorrelationConsequences

/-!
# The integrated Bargmann matrix (Corollary 20.9a)

The weighted outer product has integrable entries as soon as its trace is
integrable and the components of the lift are continuous. Its entrywise
integral is positive semidefinite and has trace equal to the total mass.
The proof allows zero mass and does not require a normalized lift.
-/

namespace SedenionicHopf.BargmannMatrixMass

open Matrix MeasureTheory GaussianCorrelationConsequences
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ}

/-- The matrix C obtained by integrating the weighted outer product entrywise. -/
def massMatrix (lam : ℝ) (F : V → Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ x, matrixField lam F x i j

theorem massMatrix_apply (lam : ℝ) (F : V → Fin d → ℂ) (i j : Fin d) :
    massMatrix lam F i j = ∫ x, matrixField lam F x i j := rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_entry_le_density (lam : ℝ) (F : V → Fin d → ℂ) (x : V) (i j : Fin d) :
    ‖matrixField lam F x i j‖ ≤ density lam F x := by
  have hi := ProjectiveProjector.normSq_apply_le (F x) i
  have hj := ProjectiveProjector.normSq_apply_le (F x) j
  rw [Complex.normSq_eq_norm_sq] at hi hj
  rw [density_eq, matrixField, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  simp only [ProjectiveProjector.outer, norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖F x i‖ - ‖F x j‖)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem posSemidef_matrixField (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    (matrixField lam F x).PosSemidef := by
  have hM := ProjectiveProjector.posSemidef_outer (F x)
  rw [matrixField]
  constructor
  · unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_smul, star_trivial, hM.isHermitian.eq]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hM.2 v)
    apply Complex.nonneg_iff.mpr
    constructor
    · simpa only [Complex.smul_re, smul_eq_mul] using
        mul_nonneg (Real.exp_nonneg (-Real.pi * lam * ‖x‖ ^ 2)) hre
    · simp only [Complex.smul_im, smul_eq_mul, ← him, mul_zero]

variable {lam : ℝ} {F : V → Fin d → ℂ}

theorem integrable_entry (hF : ∀ i, Continuous (fun x => F x i))
    (hb : Integrable (density lam F)) (i j : Fin d) :
    Integrable (fun x => matrixField lam F x i j) := by
  have hw : Continuous (fun x : V => Real.exp (-Real.pi * lam * ‖x‖ ^ 2)) := by fun_prop
  have hc : Continuous (fun x => matrixField lam F x i j) :=
    hw.smul ((hF i).mul (Complex.continuous_conj.comp (hF j)))
  exact hb.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_entry_le_density lam F x i j)

theorem trace_massMatrix (hF : ∀ i, Continuous (fun x => F x i))
    (hb : Integrable (density lam F)) :
    Matrix.trace (massMatrix lam F) = ((∫ x, density lam F x : ℝ) : ℂ) := by
  calc
    _ = ∫ x, Matrix.trace (matrixField lam F x) := by
      simp only [Matrix.trace, Matrix.diag_apply, massMatrix_apply]
      exact (integral_finset_sum Finset.univ (fun i _ => integrable_entry hF hb i i)).symm
    _ = _ := by
      simp_rw [trace_matrixField, density_eq]
      rw [integral_complex_ofReal]

/-- The quadratic form of C is the integral of the pointwise quadratic forms. -/
theorem quadratic_massMatrix (hF : ∀ i, Continuous (fun x => F x i))
    (hb : Integrable (density lam F)) (v : Fin d → ℂ) :
    star v ⬝ᵥ (massMatrix lam F *ᵥ v) =
      ∫ x, star v ⬝ᵥ (matrixField lam F x *ᵥ v) := by
  have hij (i j : Fin d) :
      Integrable (fun x => star v i * (matrixField lam F x i j * v j)) :=
    ((integrable_entry hF hb i j).mul_const (v j)).const_mul (star v i)
  simp only [Matrix.mulVec, dotProduct, massMatrix_apply, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hij i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hij i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_mul_const]

theorem posSemidef_massMatrix (hF : ∀ i, Continuous (fun x => F x i))
    (hb : Integrable (density lam F)) :
    (massMatrix lam F).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    change conj (∫ x, matrixField lam F x j i) = ∫ x, matrixField lam F x i j
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (posSemidef_matrixField lam F x).isHermitian.apply i j)
  · intro v
    rw [quadratic_massMatrix hF hb v]
    let q (x : V) := star v ⬝ᵥ (matrixField lam F x *ᵥ v)
    have hq (x : V) : 0 ≤ (q x).re ∧ 0 = (q x).im :=
      Complex.nonneg_iff.mp ((posSemidef_matrixField lam F x).2 v)
    have hreal (x : V) : q x = ((q x).re : ℂ) := by
      exact Complex.ext rfl (hq x).2.symm
    calc
      (0 : ℂ) ≤ ((∫ x, (q x).re : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (integral_nonneg fun x => (hq x).1)
      _ = ∫ x, q x := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hreal x).symm)

end

end SedenionicHopf.BargmannMatrixMass
