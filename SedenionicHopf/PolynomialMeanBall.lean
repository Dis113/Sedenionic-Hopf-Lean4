import SedenionicHopf.AnalyticTaylorBound
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Fixed-order mean-to-pointwise estimates on actual normed-space balls

The compact integration domain is the actual closed unit ball. Its
measure is the pullback of Haar measure along the subtype inclusion.
All dilation and translation identities below concern actual integrals.
-/

namespace SedenionicHopf.PolynomialMeanBall

open MeasureTheory Metric Set
open scoped Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev UnitBall (E : Type*) [NormedAddCommGroup E] := closedBall (0 : E) 1

instance unitBall_compactSpace : CompactSpace (UnitBall E) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)

/-- Haar measure on the actual closed unit ball, retaining its subtype
topology and its original normed-space coordinates. -/
def unitBallMeasure (μ : Measure E) : Measure (UnitBall E) :=
  Measure.comap Subtype.val μ

variable (μ : Measure E) [μ.IsAddHaarMeasure]

instance unitBallMeasure_isFiniteMeasure : IsFiniteMeasure (unitBallMeasure μ) where
  measure_univ_lt_top := by
    rw [unitBallMeasure, (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply]
    simpa [Metric.closedBall, dist_eq_norm] using
      (isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)

instance unitBallMeasure_isOpenPosMeasure : (unitBallMeasure μ).IsOpenPosMeasure where
  open_pos U hU hUne := by
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hUne
    have hxV : (x : E) ∈ V := by
      change x ∈ Subtype.val ⁻¹' V
      rwa [hVU]
    have hxclosure : (x : E) ∈ closure (ball (0 : E) 1) := by
      rw [closure_ball (0 : E) one_ne_zero]
      exact x.property
    have hne : (V ∩ ball (0 : E) 1).Nonempty :=
      mem_closure_iff_nhds.mp hxclosure V (hV.mem_nhds hxV)
    have hpos : 0 < μ (V ∩ ball (0 : E) 1) :=
      (hV.inter isOpen_ball).measure_pos μ hne
    have hsub : V ∩ ball (0 : E) 1 ⊆ Subtype.val '' U := by
      intro y hy
      refine ⟨⟨y, ball_subset_closedBall hy.2⟩, ?_, rfl⟩
      rw [← hVU]
      exact hy.1
    rw [unitBallMeasure, (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply]
    exact ne_of_gt (hpos.trans_le (measure_mono hsub))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem unitBallMeasure_real_univ :
    (unitBallMeasure μ).real univ = μ.real (closedBall (0 : E) 1) := by
  have himage : Subtype.val '' (univ : Set (UnitBall E)) = closedBall (0 : E) 1 := by
    ext x
    simp
  rw [measureReal_def, measureReal_def, unitBallMeasure,
    (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply, himage]

/-- The literal coordinate inclusion of the compact unit ball. -/
def unitBallCoordinates : C(UnitBall E, E) := ⟨Subtype.val, continuous_subtype_val⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation of an actual closed-ball integral. -/
theorem integral_closedBall_add (f : E → ℝ) (x : E) (r : ℝ) :
    (∫ y in closedBall (0 : E) r, f (x + y) ∂μ) = ∫ y in closedBall x r, f y ∂μ := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  rw [← integral_add_left_eq_self ((closedBall x r).indicator f) x]
  apply integral_congr_ae
  filter_upwards with y
  have hy : x + y ∈ closedBall x r ↔ y ∈ closedBall (0 : E) r := by
    simp [mem_closedBall, dist_eq_norm]
  by_cases h : y ∈ closedBall (0 : E) r
  · simp [h, hy.mpr h]
  · simp [h, mt hy.mp h]

/-- The actual Jacobian factor for translating and dilating the compact
unit-ball integral. This is valid for arbitrary input functions. -/
theorem integral_unitBall_dilate (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y : UnitBall E, f (x + r • (y : E)) ∂unitBallMeasure μ) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x r, f y ∂μ := by
  calc
    _ = ∫ y in closedBall (0 : E) 1, f (x + r • y) ∂μ :=
      integral_subtype_comap measurableSet_closedBall (fun y => f (x + r • y))
    _ = _ := by
      rw [Measure.setIntegral_comp_smul_of_pos μ (fun y => f (x + y))
        (closedBall (0 : E) 1) hr]
      rw [smul_unitClosedBall, Real.norm_of_nonneg hr.le, integral_closedBall_add]
      rfl

/-- Fixed-order interpolation on the literal closed ball. The constant
depends only on the real source space, its Haar measure, and the fixed
Taylor order; it is chosen before the analytic function and center. -/
theorem exists_closedBall_mean_remainder_bound {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : E → ℝ) (p : FormalMultilinearSeries ℝ E ℝ) (x : E),
        HasFPowerSeriesAt f p x → ∀ r A : ℝ, 0 < r →
        ContinuousOn f (closedBall x r) →
        (∀ y : E, 0 ≤ f y) →
        (∀ h : E, ‖h‖ ≤ r → ‖f (x + h) - p.partialSum k h‖ ≤ A * r ^ k) →
        f x ≤ C * ((r ^ Module.finrank ℝ E)⁻¹ *
          (∫ y in closedBall x r, f y ∂μ) + μ.real (closedBall (0 : E) 1) * (A * r ^ k)) := by
  obtain ⟨C, hC, hbound⟩ := AnalyticTaylorBound.exists_mean_remainder_bound
    (unitBallMeasure μ) (unitBallCoordinates (E := E)) ⟨0, by simp⟩ rfl hk
  refine ⟨C, hC, ?_⟩
  intro f p x hp r A hr hcont hnonneg herror
  have hnorm (y : UnitBall E) : ‖r • (y : E)‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hy : ‖(y : E)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using y.property
    simpa using mul_le_mul_of_nonneg_left hy hr.le
  have hmem (y : UnitBall E) : x + r • (y : E) ∈ closedBall x r := by
    simpa [mem_closedBall, dist_eq_norm] using hnorm y
  have hcontinuous : Continuous (fun y : UnitBall E => f (x + r • (y : E))) :=
    hcont.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val)) hmem
  have hint : Integrable (fun y : UnitBall E => f (x + r • (y : E))) (unitBallMeasure μ) :=
    integrableOn_univ.mp (hcontinuous.continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ)
  have h := hbound f p x hp r A hint (fun y => hnonneg _) (fun y => herror _ (hnorm y))
  simpa only [unitBallCoordinates, ContinuousMap.coe_mk,
    integral_unitBall_dilate μ f x hr, unitBallMeasure_real_univ] using h

/-- A normalized integral on a larger ball controls the actual center
value once a fixed-order Taylor remainder is available. The only
dimension factor is the true real source dimension in the Haar
Jacobian; the constant is independent of every target space. -/
theorem exists_largeBall_mean_remainder_bound {k : ℕ} (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (f : E → ℝ) (p : FormalMultilinearSeries ℝ E ℝ) (x : E),
        HasFPowerSeriesAt f p x → ∀ r T A ε : ℝ, 0 < r → 0 ≤ ε →
        ContinuousOn f (closedBall x r) →
        IntegrableOn f (ball (0 : E) T) μ →
        (∀ y : E, 0 ≤ f y) → r + ‖x‖ < T →
        (∫ y in ball (0 : E) T, f y ∂μ) / μ.real (ball (0 : E) T) ≤ ε →
        (∀ h : E, ‖h‖ ≤ r → ‖f (x + h) - p.partialSum k h‖ ≤ A * r ^ k) →
        f x ≤ D * (T ^ Module.finrank ℝ E * (r ^ Module.finrank ℝ E)⁻¹ * ε +
          A * r ^ k) := by
  obtain ⟨C, hC, hbound⟩ := exists_closedBall_mean_remainder_bound μ hk
  let V := μ.real (closedBall (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  refine ⟨C * V, mul_pos hC hV, ?_⟩
  intro f p x hp r T A ε hr hε hcont hint hnonneg hmargin hmean herror
  have hT : 0 < T := lt_of_lt_of_le hr (by linarith [norm_nonneg x])
  have hsub : closedBall x r ⊆ ball (0 : E) T :=
    closedBall_subset_ball' (by simpa only [dist_zero_right] using hmargin)
  have hvolume : 0 < μ.real (ball (0 : E) T) := ENNReal.toReal_pos
    (measure_ball_pos μ (0 : E) hT).ne' measure_ball_lt_top.ne
  have hlocal : (∫ y in closedBall x r, f y ∂μ) ≤ ∫ y in ball (0 : E) T, f y ∂μ :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hsub)
  have hglobal : (∫ y in ball (0 : E) T, f y ∂μ) ≤
      μ.real (ball (0 : E) T) * ε := by
    simpa only [mul_comm] using (div_le_iff₀ hvolume).mp hmean
  have hvol_le : μ.real (ball (0 : E) T) ≤ T ^ Module.finrank ℝ E * V := by
    calc
      _ ≤ μ.real (closedBall (0 : E) T) :=
        measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne
      _ = _ := Measure.addHaar_real_closedBall' μ (0 : E) hT.le
  have hintegral : (∫ y in closedBall x r, f y ∂μ) ≤
      T ^ Module.finrank ℝ E * V * ε :=
    hlocal.trans (hglobal.trans (mul_le_mul_of_nonneg_right hvol_le hε))
  calc
    f x ≤ C * ((r ^ Module.finrank ℝ E)⁻¹ * (∫ y in closedBall x r, f y ∂μ) +
        V * (A * r ^ k)) := hbound f p x hp r A hr hcont hnonneg herror
    _ ≤ C * ((r ^ Module.finrank ℝ E)⁻¹ *
        (T ^ Module.finrank ℝ E * V * ε) + V * (A * r ^ k)) := by
      gcongr
    _ = (C * V) * (T ^ Module.finrank ℝ E * (r ^ Module.finrank ℝ E)⁻¹ * ε +
        A * r ^ k) := by ring

end

end SedenionicHopf.PolynomialMeanBall
