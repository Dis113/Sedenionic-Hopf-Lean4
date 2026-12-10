import SedenionicHopf.PolynomialMeanBound
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Average

/-!
# A common evaluation point with explicit dimension loss (§20.3)

Maximizing the absolute determinant in the unit ball of the integral norm
gives an Auerbach basis. Averaging the sum of its absolute values selects
one point that works simultaneously for the full space of functions.
-/

namespace SedenionicHopf.IntegralEvaluationPoint

open Module MeasureTheory Set

noncomputable section

section Auerbach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_unit_preimage (L : E →ₗ[ℝ] F) (hL : Function.Injective L) :
    IsCompact {q : E | ‖L q‖ ≤ 1} := by
  obtain ⟨C, _, hC⟩ := L.injective_iff_antilipschitz.mp hL
  have hc := isClosed_le L.continuous_of_finiteDimensional.norm
    (continuous_const (y := (1 : ℝ)))
  apply (isCompact_closedBall (0 : E) (C : ℝ)).of_isClosed_subset hc
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC.le_mul_norm (map_zero L) q).trans
    (mul_le_of_le_one_right C.coe_nonneg hq)

/-- Auerbach's bounds for the norm induced by any injective real linear map. -/
theorem exists_bounded_basis (L : E →ₗ[ℝ] F) (hL : Function.Injective L) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i, ‖L (b i)‖ ≤ 1) ∧ ∀ q i, ‖b.repr q i‖ ≤ ‖L q‖ := by
  classical
  let ι := Fin (finrank ℝ E)
  let e : Basis ι ℝ E := finBasis ℝ E
  let S : Set (ι → E) := univ.pi (fun _ => {q : E | ‖L q‖ ≤ 1})
  have hS : IsCompact S := isCompact_univ_pi (fun _ => compact_unit_preimage L hL)
  have hcont : Continuous (fun v : ι → E => ‖e.det v‖) := by
    have hm : Continuous (fun v : ι → E => e.toMatrix v) := by
      apply continuous_matrix
      intro i j
      exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    exact hm.matrix_det.norm
  have hpos (q : E) (hq : q ≠ 0) : 0 < ‖L q‖ :=
    norm_pos_iff.mpr (by simpa only [map_zero] using hL.ne hq)
  have hscale (q : E) (hq : q ≠ 0) : ‖L (‖L q‖⁻¹ • q)‖ ≤ 1 := by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos q hq).ne']
  -- The admissible tuples include a basis even when the dimension is zero.
  have hu (i : ι) : IsUnit ‖L (e i)‖⁻¹ :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (hpos _ (e.ne_zero i)).ne')
  have he : ⇑(e.isUnitSMul hu) ∈ S := by
    intro i _
    rw [Basis.isUnitSMul_apply]
    exact hscale _ (e.ne_zero i)
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨_, he⟩ hcont.continuousOn
  have hd : 0 < ‖e.det v‖ :=
    (norm_pos_iff.mpr (e.isUnit_det (e.isUnitSMul hu)).ne_zero).trans_le (hmax he)
  obtain ⟨hli, hsp⟩ := (is_basis_iff_det e).mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hd))
  let b := Basis.mk hli hsp.ge
  refine ⟨b, ?_, ?_⟩
  · intro i
    rw [show b i = v i from Basis.mk_apply hli hsp.ge i]
    exact hv i (mem_univ i)
  -- Replacing column i by any vector in the unit ball controls coordinate i.
  have hcoord (q : E) (hq : ‖L q‖ ≤ 1) (i : ι) : ‖b.coord i q‖ ≤ 1 := by
    have hmem : Function.update v i q ∈ S := by
      intro j _
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact hq
      · rw [Function.update_of_ne hj]
        exact hv j (mem_univ j)
    have heq : e.det v * b.coord i q = e.det (Function.update v i q) :=
      DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) q
    apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [mul_one, ← norm_mul, heq]
    exact hmax hmem
  intro q i
  by_cases hq : q = 0
  · simp [hq]
  have hc := hcoord _ (hscale q hq) i
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hpos q hq), mul_one] at hc
  exact hc

end Auerbach

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- A family of n real continuous functions with integral norms at most one
has a point where their absolute values sum to at most n divided by the mass. -/
private theorem exists_sum_point (μ : Measure K) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real univ) {n : ℕ} (f : Fin n → C(K, ℝ))
    (hf : ∀ i, (∫ y, ‖f i y‖ ∂μ) ≤ 1) :
    ∃ x : K, (∑ i, ‖f i x‖) ≤ (n : ℝ) / μ.real univ := by
  have hμ0 : μ ≠ 0 := by
    intro h
    simp [h, measureReal_def] at hμ
  have hi (i : Fin n) : Integrable (fun y => ‖f i y‖) μ := by
    apply (integrable_const (μ := μ) ‖f i‖).mono' (f i).continuous.norm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      rw [norm_norm]
      exact (f i).norm_coe_le_norm y
  have hs : Integrable (fun y => ∑ i, ‖f i y‖) μ :=
    integrable_finset_sum _ (fun i _ => hi i)
  obtain ⟨x, hx⟩ := exists_le_average hμ0 hs
  refine ⟨x, hx.trans ?_⟩
  rw [average_eq, smul_eq_mul, integral_finset_sum _ (fun i _ => hi i),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hμ.le)
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp

/-- One point works for every member of V with coefficient equal to the
dimension divided by the mass, including dimension zero. -/
theorem exists_evaluation_point (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : 0 < μ.real univ) (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] :
    ∃ x : K, ∀ p : C(K, ℝ), p ∈ V →
      ‖p x‖ ≤ ((finrank ℝ V : ℝ) / μ.real univ) * ∫ y, ‖p y‖ ∂μ := by
  let L : V →ₗ[ℝ] Lp ℝ 1 μ :=
    (ContinuousMap.toLp 1 μ ℝ).toLinearMap.comp V.subtype
  have hL : Function.Injective L := by
    intro p q hpq
    apply Subtype.ext
    exact ContinuousMap.toLp_injective μ hpq
  have hnorm (q : V) : ‖L q‖ = ∫ y, ‖q.val y‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := (1 : ENNReal)) μ q.val] with y hy
    exact congrArg norm hy
  obtain ⟨b, hb, hc⟩ := exists_bounded_basis L hL
  obtain ⟨x, hx⟩ := exists_sum_point μ hμ (fun i => (b i).val)
    (fun i => (hnorm (b i)).symm.le.trans (hb i))
  refine ⟨x, ?_⟩
  intro p hp
  let q : V := ⟨p, hp⟩
  let ev : V →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).toLinearMap.comp V.subtype
  have he : p x = ∑ i, b.repr q i • (b i).val x := by
    have hh := congrArg ev (b.sum_repr q)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh.symm
  calc
    ‖p x‖ ≤ ∑ i, ‖(b i).val x‖ * ‖L q‖ := by
      rw [he]
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hc q i) (norm_nonneg _)
    _ = (∑ i, ‖(b i).val x‖) * ‖L q‖ := (Finset.sum_mul ..).symm
    _ ≤ ((finrank ℝ V : ℝ) / μ.real univ) * ‖L q‖ :=
      mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = _ := by rw [hnorm]

end

end SedenionicHopf.IntegralEvaluationPoint
