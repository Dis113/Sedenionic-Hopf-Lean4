import SedenionicHopf.IntegratedMatrixOverlap
import SedenionicHopf.MatrixMassSpectrum
import SedenionicHopf.BargmannWindowMass

/-!
# Corollary 20.9a and a rank-sensitive refinement

The same lift as in Lemma 20.9 has exact energy determined by its integrated
matrix. The lower equality is valid even at mass zero. The upper equality
uses positive mass to exclude rank zero. The supplementary rank estimate is
written without division in the inequality, so it covers every rank.
-/

namespace SedenionicHopf.Chapter20MatrixMass

open MeasureTheory GaussianCorrelationConsequences BargmannMatrixMass
  MatrixMassSpectrum IntegratedMatrixOverlap

open scoped ComplexOrder

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d : ℕ}

/-- The mass, energy, extremizers and the strengthening using the actual rank. -/
def MatrixMassConclusions (n : ℕ) (lam : ℝ) (F : V → Fin d → ℂ) : Prop :=
  let C := massMatrix lam F
  let m := ∫ x, density lam F x
  let I := ∫ ξ, ‖deconvolved lam F ξ‖ ^ 2
  C.PosSemidef ∧ C.trace = (m : ℂ) ∧
    (I : ℂ) = (lam ^ n : ℝ) * (C * C).trace ∧
    I = lam ^ n * (C * C).trace.re ∧
    lam ^ n / (d : ℝ) * m ^ 2 ≤ I ∧ I ≤ lam ^ n * m ^ 2 ∧
    (I = lam ^ n / (d : ℝ) * m ^ 2 ↔ C = ((m / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    (0 < m → (I = lam ^ n * m ^ 2 ↔ C.rank = 1)) ∧
    lam ^ n * m ^ 2 ≤ (C.rank : ℝ) * I ∧
    (lam ^ n * m ^ 2 = (C.rank : ℝ) * I ↔ C * C = ((m / (C.rank : ℝ) : ℝ) : ℂ) • C)

/-- The matrix part of Corollary 20.9a for any orthogonal complex structure. -/
theorem corollary_20_9a (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    MatrixMassConclusions n lam (BargmannLift.lift cs T G) := by
  let F := BargmannLift.lift cs T G
  let C := massMatrix lam F
  let I := ∫ ξ, ‖deconvolved lam F ξ‖ ^ 2
  have hF : ∀ i, Continuous (fun x => F x i) :=
    fun i => (continuous_apply i).comp (BargmannLift.continuous_lift cs hG)
  have hb := Chapter20GaussianCorrelation.integrable_density cs hlam hG
  have hC : C.PosSemidef := posSemidef_massMatrix hF hb
  have ht : C.trace = ((∫ x, density lam F x : ℝ) : ℂ) := trace_massMatrix hF hb
  have hm : C.trace.re = ∫ x, density lam F x := congrArg Complex.re ht
  have hc := deconvolved_norm_sq_integral_eq cs n hdim hlam hG hT0
  have he : I = lam ^ n * (C * C).trace.re := by
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re hc
  have hl : 0 < lam ^ n := pow_pos hlam n
  refine ⟨hC, ht, hc, he, ?_⟩
  dsimp only [I, F] at he
  have hs : lam ^ n / (d : ℝ) * C.trace.re ^ 2 = lam ^ n * (C.trace.re ^ 2 / (d : ℝ)) := by ring
  rw [← hm, he, hs, mul_left_comm (C.rank : ℝ) (lam ^ n)]
  refine ⟨mul_le_mul_of_nonneg_left (trace_lower hC hd) hl.le,
    mul_le_mul_of_nonneg_left (trace_upper hC) hl.le, ?_, ?_,
    mul_le_mul_of_nonneg_left (trace_rank_lower hC) hl.le, ?_⟩
  · rw [mul_right_inj' hl.ne']
    exact trace_lower_eq_iff hC hd
  · intro hpos
    rw [mul_right_inj' hl.ne']
    exact trace_upper_eq_iff hC hpos
  · rw [mul_right_inj' hl.ne']
    exact trace_rank_lower_eq_iff hC

local instance complexEuclideanMeasurableSpace (n : ℕ) :
    MeasurableSpace (EuclideanSpace ℂ (Fin n)) := borel _

local instance complexEuclideanBorelSpace (n : ℕ) :
    BorelSpace (EuclideanSpace ℂ (Fin n)) := ⟨rfl⟩

/-- **Corollary 20.9a** on the literal source ℂⁿ, including the two window bounds.
The window assumption is used only in the second conjunct. -/
theorem corollary_20_9a_complex (n : ℕ) (hd : 0 < d) {lam T : ℝ} (hlam : 0 < lam)
    {G : EuclideanSpace ℂ (Fin n) → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    let F := BargmannLift.lift (ComplexStructure.canonical n) T G
    MatrixMassConclusions n lam F ∧
    ∀ M S : ℝ, 0 ≤ M → (∀ᵐ w ∂BargmannLift.ballMeasure T,
      ‖BargmannLift.toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M) →
      1 ≤ S → lam = 1 + (S ^ 2)⁻¹ →
      (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) ≤ (4 * lam ^ 3) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 ∧
      (4 * lam ^ 3) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 ≤
        (32 : ℝ) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  refine ⟨corollary_20_9a (ComplexStructure.canonical n) n hdim hd hlam hG hT0, ?_⟩
  intro M S hM0 hM hS he
  subst lam
  exact BargmannWindowMass.window_deconvolved_norm_sq_integral_le
    (ComplexStructure.canonical n) n hdim hG hT0 hM0 hM hS

end
end SedenionicHopf.Chapter20MatrixMass
