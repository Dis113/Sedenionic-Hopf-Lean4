import SedenionicHopf.PolynomialMeanBall
import SedenionicHopf.IntegralEvaluationPoint

/-!
# A common evaluation point for all polynomials of bounded degree

The image of the evaluation map has dimension at most `(k+1)^m` by
counting monomials with individual exponents at most `k`. The good point
depends only on the coordinates, the measure and the degree bound.
-/

namespace SedenionicHopf.PolynomialEvaluationPoint

open MeasureTheory Metric PolynomialMeanBall

noncomputable section

/-- Individual bounds on the exponents give the elementary dimension bound. -/
theorem finrank_restrictDegree_le (m k : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictDegree (Fin m) ℝ k) ≤ (k + 1) ^ m := by
  let A := {s : Fin m →₀ ℕ // ∀ i, s i ≤ k}
  let f : A → (Fin m → Fin (k + 1)) := fun s i => ⟨s.val i, Nat.lt_succ_of_le (s.property i)⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  letI : Fintype A := Fintype.ofInjective f hi
  let b : Basis A ℝ (MvPolynomial.restrictDegree (Fin m) ℝ k) :=
    MvPolynomial.basisRestrictSupport ℝ _
  rw [Module.finrank_eq_card_basis b]
  simpa using Fintype.card_le_of_injective f hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One point works for every polynomial of degree at most `k`, even when
the polynomial is selected after the point. -/
theorem exists_unitBall_point (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin (Module.finrank ℝ E)) ℝ E) (k : ℕ) :
    ∃ x : UnitBall E, ∀ q : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ, q.totalDegree ≤ k →
      ‖MvPolynomial.eval (fun i => b.repr (x : E) i) q‖ ≤
        ((k : ℝ) + 1) ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1) *
          ∫ y : UnitBall E, ‖MvPolynomial.eval (fun i => b.repr (y : E) i) q‖ ∂unitBallMeasure μ := by
  let m := Module.finrank ℝ E
  let c : C(UnitBall E, Fin m → ℝ) :=
    ⟨fun y i => b.repr (y : E) i, continuous_pi fun i =>
      (b.coord i).continuous_of_finiteDimensional.comp continuous_subtype_val⟩
  let P := MvPolynomial.restrictDegree (Fin m) ℝ k
  let L : P →ₗ[ℝ] C(UnitBall E, ℝ) := (PolynomialMeanBound.evaluationMap c).comp P.subtype
  have hv : 0 < (unitBallMeasure μ).real Set.univ := by
    rw [unitBallMeasure_real_univ]
    exact ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  obtain ⟨x, hx⟩ := IntegralEvaluationPoint.exists_evaluation_point (K := UnitBall E) (unitBallMeasure μ) hv
    (LinearMap.range L)
  have hdim : (Module.finrank ℝ (LinearMap.range L) : ℝ) ≤ ((k : ℝ) + 1) ^ m := by
    exact_mod_cast (LinearMap.finrank_range_le L).trans (finrank_restrictDegree_le m k)
  refine ⟨x, ?_⟩
  intro q hq
  have hmem : q ∈ P := MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin m) ℝ k
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq)
  have he := hx (L ⟨q, hmem⟩) ⟨⟨q, hmem⟩, rfl⟩
  rw [unitBallMeasure_real_univ] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hdim measureReal_nonneg)
    (integral_nonneg (fun _ => norm_nonneg _)))

end
end SedenionicHopf.PolynomialEvaluationPoint
