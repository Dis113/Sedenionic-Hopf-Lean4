import SedenionicHopf.PolynomialMeanBall
import SedenionicHopf.PolynomialEvaluationPoint

/-!
# Polynomial dependence on the truncation order at the centre of a ball

Expand each multilinear term in a basis, including affine changes of
the argument. A single point that controls evaluation of every polynomial
of bounded degree can then be moved to the centre of the ball. The
change of variables only costs the factor `2 ^ finrank ℝ E`.
-/

namespace SedenionicHopf.PolynomialCenterBound

open MeasureTheory Metric PolynomialMeanBall

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual Taylor polynomial of order strictly below `k` remains a
polynomial of degree at most `k - 1` after translation and dilation. -/
theorem exists_affine_partialSum_polynomial {m : ℕ} (b : Basis (Fin m) ℝ E)
    (k : ℕ) (p : FormalMultilinearSeries ℝ E ℝ) (r t : ℝ) (z : E) :
    ∃ q : MvPolynomial (Fin m) ℝ, q.totalDegree ≤ k - 1 ∧ ∀ y : E,
      MvPolynomial.eval (fun i => b.repr y i) q = p.partialSum k (r • (z + t • y)) := by
  let a : Fin m → MvPolynomial (Fin m) ℝ := fun i =>
    MvPolynomial.C (r * b.repr z i) + MvPolynomial.C (r * t) * MvPolynomial.X i
  have ha (i : Fin m) : (a i).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    refine max_le ?_ ((MvPolynomial.totalDegree_mul _ _).trans ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  have he (i : Fin m) (y : E) :
      MvPolynomial.eval (fun j => b.repr y j) (a i) = b.repr (r • (z + t • y)) i := by
    simp [a, Finsupp.add_apply, Finsupp.smul_apply]
    ring
  let q : ℕ → MvPolynomial (Fin m) ℝ := fun j =>
    ∑ v : Fin j → Fin m, (∏ l, a (v l)) * MvPolynomial.C (p j (fun l => b (v l)))
  refine ⟨∑ j ∈ Finset.range k, q j, ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    dsimp only [q]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro v _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, add_zero]
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑ _l : Fin j, (1 : ℕ) := Finset.sum_le_sum (fun l _ => ha (v l))
      _ = j := by simp
      _ ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
  · intro y
    rw [map_sum, FormalMultilinearSeries.partialSum]
    apply Finset.sum_congr rfl
    intro j _
    let u := r • (z + t • y)
    have h := (p j).map_sum (α := fun _ => Fin m)
      (fun (_ : Fin j) i => b.repr u i • b i)
    rw [b.sum_repr] at h
    rw [h]
    dsimp only [q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_mul, map_prod, MvPolynomial.eval_C,
      (p j).map_smul_univ (fun i => b.repr u (v i)) (fun i => b (v i)), smul_eq_mul]
    simp only [he, u]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Moving a point of the unit ball to zero by a homothety and a
translation sends the whole ball into itself. -/
theorem halfBall_integral_le (f : E → ℝ) (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z)
    (x : UnitBall E) :
    (∫ y : UnitBall E, f (-(1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (y : E))
      ∂unitBallMeasure μ) ≤
    (2 : ℝ) ^ Module.finrank ℝ E * ∫ y : UnitBall E, f (y : E) ∂unitBallMeasure μ := by
  let z := -(1 / 2 : ℝ) • (x : E)
  have hx : ‖(x : E)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using x.property
  have hsub : closedBall z (1 / 2 : ℝ) ⊆ closedBall (0 : E) 1 := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hi : IntegrableOn f (closedBall (0 : E) 1) μ :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hu : (∫ y : UnitBall E, f (y : E) ∂unitBallMeasure μ) =
      ∫ y in closedBall (0 : E) 1, f y ∂μ := integral_subtype_comap measurableSet_closedBall f
  rw [integral_unitBall_dilate μ f z (by norm_num : (0 : ℝ) < 1 / 2), hu,
    show (((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹) = 2 ^ Module.finrank ℝ E by
      rw [one_div, inv_pow, inv_inv]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall hsub)

/-- It suffices to control evaluation at one point, uniformly in the
polynomial. That point is allowed to depend on the degree and the basis. -/
theorem partialSum_center_bound_of_point (k : ℕ) (p : FormalMultilinearSeries ℝ E ℝ)
    (r : ℝ) {D : ℝ} (hD : 0 ≤ D) {m : ℕ} (b : Basis (Fin m) ℝ E)
    (x : UnitBall E)
    (hx : ∀ q : MvPolynomial (Fin m) ℝ, q.totalDegree ≤ k - 1 →
      ‖MvPolynomial.eval (fun i => b.repr (x : E) i) q‖ ≤ D *
        ∫ y : UnitBall E, ‖MvPolynomial.eval (fun i => b.repr (y : E) i) q‖ ∂unitBallMeasure μ) :
    ‖p.partialSum k 0‖ ≤ D * (2 : ℝ) ^ Module.finrank ℝ E *
      ∫ y : UnitBall E, ‖p.partialSum k (r • (y : E))‖ ∂unitBallMeasure μ := by
  obtain ⟨q, hq, he⟩ := exists_affine_partialSum_polynomial b k p r (1 / 2)
    (-(1 / 2 : ℝ) • (x : E))
  let f := fun z : E => ‖p.partialSum k (r • z)‖
  have hf : Continuous f :=
    ((p.partialSum_continuous k).comp (continuous_const.smul continuous_id)).norm
  have h := hx q hq
  simp_rw [he] at h
  have hz : -(1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • (x : E) = 0 := by
    rw [neg_smul, neg_add_cancel]
  rw [hz, smul_zero] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (halfBall_integral_le μ f hf
    (fun _ => norm_nonneg _) x) hD)

/-- Explicit bound with the exact number of Taylor terms, for every
finite-dimensional real normed space and Haar normalization. -/
theorem partialSum_center_bound_sharp_order (k : ℕ) (p : FormalMultilinearSeries ℝ E ℝ)
    (r : ℝ) :
    ‖p.partialSum k 0‖ ≤ ((k : ℝ) ^ Module.finrank ℝ E /
      μ.real (closedBall (0 : E) 1) * (2 : ℝ) ^ Module.finrank ℝ E) *
        ∫ y : UnitBall E, ‖p.partialSum k (r • (y : E))‖ ∂unitBallMeasure μ := by
  cases k with
  | zero => simp [FormalMultilinearSeries.partialSum]
  | succ j =>
    let b := Module.finBasis ℝ E
    obtain ⟨x, hx⟩ := PolynomialEvaluationPoint.exists_unitBall_point μ b j
    rw [Nat.cast_succ]
    exact partialSum_center_bound_of_point μ (j + 1) p r
      (div_nonneg (by positivity) measureReal_nonneg) b x hx

/-- A convenient uniform polynomial in the order `k` bounding the norm at
zero by the actual integral of the norm over the unit ball. -/
theorem partialSum_center_bound (k : ℕ) (p : FormalMultilinearSeries ℝ E ℝ) (r : ℝ) :
    ‖p.partialSum k 0‖ ≤ (((k : ℝ) + 1) ^ Module.finrank ℝ E /
      μ.real (closedBall (0 : E) 1) * (2 : ℝ) ^ Module.finrank ℝ E) *
        ∫ y : UnitBall E, ‖p.partialSum k (r • (y : E))‖ ∂unitBallMeasure μ := by
  refine (partialSum_center_bound_sharp_order μ k p r).trans ?_
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => norm_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end
end SedenionicHopf.PolynomialCenterBound
