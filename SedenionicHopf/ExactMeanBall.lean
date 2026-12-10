import SedenionicHopf.PolynomialCenterBound

/-!
# Center interpolation for signed analytic errors in Lemmas 20.3 and 20.8

The Taylor polynomial approximates a signed function. Only a continuous
majorant of its absolute value is integrated. All inequalities for the
majorant are local to the given open ball.
-/

namespace SedenionicHopf.ExactMeanBall

open MeasureTheory Metric Set PolynomialMeanBall

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Center evaluation with the volume of the original mean ball retained. -/
theorem signed_mean_remainder_bound {k : ℕ} (hk : 0 < k)
    (f g : E → ℝ) (p : FormalMultilinearSeries ℝ E ℝ) (x : E)
    (hp : HasFPowerSeriesAt f p x) (r T A ε : ℝ) (hr : 0 < r) (hε : 0 ≤ ε)
    (hcont : ContinuousOn g (closedBall x r)) (hint : IntegrableOn g (ball (0 : E) T) μ)
    (hdom : ∀ y ∈ ball (0 : E) T, |f y| ≤ g y) (hmargin : r + ‖x‖ < T)
    (hmean : (∫ y in ball (0 : E) T, g y ∂μ) / μ.real (ball (0 : E) T) ≤ ε)
    (herror : ∀ h : E, ‖h‖ ≤ r → ‖f (x + h) - p.partialSum k h‖ ≤ A * r ^ k) :
    |f x| ≤ (((k : ℝ) + 1) ^ Module.finrank ℝ E * (2 : ℝ) ^ Module.finrank ℝ E) *
      (T ^ Module.finrank ℝ E * (r ^ Module.finrank ℝ E)⁻¹ * ε + A * r ^ k) := by
  let V := μ.real (closedBall (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hT : 0 < T := lt_of_lt_of_le hr (by linarith [norm_nonneg x])
  have hsub : closedBall x r ⊆ ball (0 : E) T :=
    closedBall_subset_ball' (by simpa only [dist_zero_right] using hmargin)
  have hvolume : 0 < μ.real (ball (0 : E) T) := ENNReal.toReal_pos
    (measure_ball_pos μ (0 : E) hT).ne' measure_ball_lt_top.ne
  have hlocal : (∫ y in closedBall x r, g y ∂μ) ≤ ∫ y in ball (0 : E) T, g y ∂μ :=
    setIntegral_mono_set hint (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (abs_nonneg _).trans (hdom y hy))
      (Filter.Eventually.of_forall hsub)
  have hglobal : (∫ y in ball (0 : E) T, g y ∂μ) ≤
      μ.real (ball (0 : E) T) * ε := by
    simpa only [mul_comm] using (div_le_iff₀ hvolume).mp hmean
  have hvol_le : μ.real (ball (0 : E) T) ≤ T ^ Module.finrank ℝ E * V := by
    calc
      _ ≤ μ.real (closedBall (0 : E) T) :=
        measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne
      _ = _ := Measure.addHaar_real_closedBall' μ (0 : E) hT.le
  have hintegral : (∫ y in closedBall x r, g y ∂μ) ≤
      T ^ Module.finrank ℝ E * V * ε :=
    hlocal.trans (hglobal.trans (mul_le_mul_of_nonneg_right hvol_le hε))
  have hnorm (y : UnitBall E) : ‖r • (y : E)‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hy : ‖(y : E)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using y.property
    simpa using mul_le_mul_of_nonneg_left hy hr.le
  have hmem (y : UnitBall E) : x + r • (y : E) ∈ closedBall x r := by
    simpa [mem_closedBall, dist_eq_norm] using hnorm y
  have hc : Continuous (fun y : UnitBall E => g (x + r • (y : E))) :=
    hcont.comp_continuous (continuous_const.add (continuous_const.smul continuous_subtype_val)) hmem
  have hi : Integrable (fun y : UnitBall E => g (x + r • (y : E))) (unitBallMeasure μ) :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have heval (y : UnitBall E) :
      ‖p.partialSum k (r • (y : E))‖ ≤ g (x + r • (y : E)) + A * r ^ k := by
    have hs := norm_sub_le (f (x + r • (y : E)))
      (f (x + r • (y : E)) - p.partialSum k (r • (y : E)))
    rw [sub_sub_cancel, Real.norm_eq_abs] at hs
    exact hs.trans (add_le_add (hdom _ (hsub (hmem y))) (herror _ (hnorm y)))
  have hpoly : (∫ y : UnitBall E, ‖p.partialSum k (r • (y : E))‖ ∂unitBallMeasure μ) ≤
      (r ^ Module.finrank ℝ E)⁻¹ * (T ^ Module.finrank ℝ E * V * ε) + V * (A * r ^ k) := by
    calc
      _ ≤ ∫ y : UnitBall E, g (x + r • (y : E)) + A * r ^ k ∂unitBallMeasure μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.add (integrable_const _)) (Filter.Eventually.of_forall heval)
      _ = (r ^ Module.finrank ℝ E)⁻¹ * (∫ y in closedBall x r, g y ∂μ) + V * (A * r ^ k) := by
        rw [integral_add hi (integrable_const _), integral_const, integral_unitBall_dilate μ g x hr,
          unitBallMeasure_real_univ]
        rfl
      _ ≤ _ := by gcongr
  have hcenter : p.partialSum k 0 = f x := by rw [AnalyticTaylorBound.partialSum_zero p hk, hp.coeff_zero]
  have he := PolynomialCenterBound.partialSum_center_bound μ k p r
  rw [hcenter, Real.norm_eq_abs] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq ?_)
  change (((k : ℝ) + 1) ^ Module.finrank ℝ E / V * (2 : ℝ) ^ Module.finrank ℝ E) * _ = _
  field_simp
  ring

/-- Center evaluation with the volume of the original mean ball retained. -/
theorem largeBall_mean_remainder_bound {k : ℕ} (hk : 0 < k)
    (f : E → ℝ) (p : FormalMultilinearSeries ℝ E ℝ) (x : E)
    (hp : HasFPowerSeriesAt f p x) (r T A ε : ℝ) (hr : 0 < r) (hε : 0 ≤ ε)
    (hcont : ContinuousOn f (closedBall x r)) (hint : IntegrableOn f (ball (0 : E) T) μ)
    (hnonneg : ∀ y : E, 0 ≤ f y) (hmargin : r + ‖x‖ < T)
    (hmean : (∫ y in ball (0 : E) T, f y ∂μ) / μ.real (ball (0 : E) T) ≤ ε)
    (herror : ∀ h : E, ‖h‖ ≤ r → ‖f (x + h) - p.partialSum k h‖ ≤ A * r ^ k) :
    f x ≤ (((k : ℝ) + 1) ^ Module.finrank ℝ E * (2 : ℝ) ^ Module.finrank ℝ E) *
      (T ^ Module.finrank ℝ E * (r ^ Module.finrank ℝ E)⁻¹ * ε + A * r ^ k) := by
  exact (le_abs_self _).trans (signed_mean_remainder_bound μ hk f f p x hp r T A ε
    hr hε hcont hint (fun y _ => (abs_of_nonneg (hnonneg y)).le) hmargin hmean herror)

end
end SedenionicHopf.ExactMeanBall
