import SedenionicHopf.BargmannMatrixMass
import SedenionicHopf.Chapter20GaussianCorrelation

/-!
# Integrating the two-point matrix overlap

Fubini separates each entry in the trace of the product. The change of
variables from center and displacement to the two points then identifies
the integral in Lemma 20.9 with the trace of the squared mass matrix.
-/

namespace SedenionicHopf.IntegratedMatrixOverlap

open MeasureTheory GaussianCorrelationConsequences BargmannMatrixMass

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d : ℕ}

/-- The complex integral factors entry by entry under the product measure. -/
theorem integral_trace_mul {lam : ℝ} {F : V → Fin d → ℂ}
    (hF : Continuous F) (hb : Integrable (density lam F)) :
    (∫ p : V × V, Matrix.trace (matrixField lam F p.1 * matrixField lam F p.2)
      ∂((volume : Measure V).prod volume)) =
      Matrix.trace (massMatrix lam F * massMatrix lam F) := by
  have he := integrable_entry (fun i => (continuous_apply i).comp hF) hb
  have hp (i j : Fin d) : Integrable
      (fun p : V × V => matrixField lam F p.1 i j * matrixField lam F p.2 j i)
      ((volume : Measure V).prod volume) := (he i j).mul_prod (he j i)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hp i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hp i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_prod_mul (fun x => matrixField lam F x i j) (fun y => matrixField lam F y j i)

/-- The double integral in center and displacement gives the exact complex trace. -/
theorem integral_traceOverlap_midpoint_eq {lam : ℝ} {F : V → Fin d → ℂ}
    (hF : Continuous F) (hb : Integrable (density lam F)) :
    ((∫ h, ∫ x, traceOverlap lam F (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h) : ℝ) : ℂ) =
      Matrix.trace (massMatrix lam F * massMatrix lam F) := by
  rw [integral_midpoint_eq (integrable_traceOverlap lam hF hb)]
  have he := integral_trace_mul hF hb
  simp_rw [trace_matrixField_mul] at he
  rw [integral_complex_ofReal] at he
  exact he

/-- The exact deconvolved energy identity for the actual lift, including reality
of the matrix trace. This requires neither positive mass nor positive target dimension. -/
theorem deconvolved_norm_sq_integral_eq (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T)) (hT0 : 0 ≤ T) :
    let F := BargmannLift.lift cs T G
    let C := massMatrix lam F
    ((∫ ξ, ‖deconvolved lam F ξ‖ ^ 2 : ℝ) : ℂ) = (lam ^ n : ℝ) * Matrix.trace (C * C) := by
  have he := integral_traceOverlap_midpoint_eq (BargmannLift.continuous_lift cs hG)
    (Chapter20GaussianCorrelation.integrable_density cs hlam hG)
  simp_rw [Chapter20GaussianCorrelation.correlation_integral_eq cs hlam hG hT0] at he
  rw [spectral_total_integral cs n hdim hlam
    (Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved cs hlam hG hT0)] at he
  dsimp only
  rw [← he, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hlam.ne'), one_mul]

end
end SedenionicHopf.IntegratedMatrixOverlap
