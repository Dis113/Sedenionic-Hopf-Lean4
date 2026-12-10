import SedenionicHopf.BallOverlap

/-!
# Boundary error for the average of a directional derivative

Differentiate the integral over a moving ball. Comparing the two integrals
on their intersection gives a bound uniform in the center. This argument
does not require a lattice, a choice of fundamental domain or a bound on
the derivative away from compact sets.
-/

namespace SedenionicHopf.BallDerivative

open MeasureTheory Metric Set Filter BallAverages BallOverlap
open scoped Topology Convolution

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integral_ball_reflect (g : V → ℝ) (c : V) (R : ℝ) :
    (∫ y in ball c R, g y) = ∫ y in ball (0 : V) R, g (c - y) := by
  rw [← ballIndicator_convolution, convolution_def,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ball (0 : V) R <;> simp [ballIndicator, hy]

theorem hasDerivAt_integral_ball {g : V → ℝ} (hg : ContDiff ℝ 1 g) (c u : V) (R : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y in ball (c + t • u) R, g y)
      (∫ y in ball c R, fderiv ℝ g y u) 0 := by
  let F (t : ℝ) (y : V) := g (c + t • u - y)
  let D (t : ℝ) (y : V) := fderiv ℝ g (c + t • u - y) u
  have hF (t : ℝ) : Continuous (F t) := hg.continuous.comp (by fun_prop)
  have hD : Continuous (fun p : ℝ × V => D p.1 p.2) :=
    ((hg.continuous_fderiv le_rfl).comp (by fun_prop)).clm_apply continuous_const
  have hdiff (y : V) (t : ℝ) : HasDerivAt (fun t => F t y) (D t y) t := by
    have h : HasDerivAt (fun t : ℝ => c + t • u - y) u t := by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const u).const_add c).sub_const y
    exact (hg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_closedBall (0 : V) R)).exists_bound_of_continuousOn hD.continuousOn
  have hi : IntegrableOn (F 0) (ball (0 : V) R) :=
    ((hF 0).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hD0 : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable.restrict)
    hi hD0.aestronglyMeasurable.restrict
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact fun t ht => hC (t, y) ⟨ball_subset_closedBall ht, ball_subset_closedBall hy⟩)
    (integrableOn_const.2 (Or.inr measure_ball_lt_top))
    (Eventually.of_forall fun y t _ => hdiff y t)).2
  simp_rw [integral_ball_reflect (V := V) g, integral_ball_reflect (fun y => fderiv ℝ g y u)]
  simpa only [F, D, zero_smul, add_zero] using hd

variable [Nontrivial V]

private theorem one_side {g : V → ℝ} (hg : Continuous g) {M : ℝ}
    (hb : ∀ y, ‖g y‖ ≤ M) (c z : V) {R : ℝ} (hR : 0 < R) :
    |(∫ y in ball c R, g y) - ∫ y in ball c R ∩ ball z R, g y| ≤
      M * volume.real (ball c R) * ((Module.finrank ℝ V : ℝ) * dist c z / R) := by
  let s := ball c R ∩ ball z R
  have hs : MeasurableSet s := measurableSet_ball.inter measurableSet_ball
  have hsub : s ⊆ ball c R := inter_subset_left
  have hi : IntegrableOn g (ball c R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have he : (∫ y in ball c R, g y) - ∫ y in s, g y = ∫ y in ball c R \ s, g y := by
    rw [sub_eq_iff_eq_add, ← setIntegral_union disjoint_sdiff_left hs
      (hi.mono_set diff_subset) (hi.mono_set hsub), diff_union_of_subset hsub]
  rw [he, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top) (fun y _ => hb y)).trans ?_
  rw [measureReal_diff hsub hs measure_ball_lt_top.ne]
  have hM := (norm_nonneg _).trans (hb c)
  have hv := volume_real_ball_pos c hR
  calc
    _ = M * volume.real (ball c R) * (1 - ballOverlapRatio R c z) := by
      unfold ballOverlapRatio
      dsimp [s]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ballOverlapRatio_loss_le c z hR) (by positivity)

theorem integral_ball_sub_le {g : V → ℝ} (hg : Continuous g) {M : ℝ}
    (hb : ∀ y, ‖g y‖ ≤ M) (c z : V) {R : ℝ} (hR : 0 < R) :
    |(∫ y in ball c R, g y) - ∫ y in ball z R, g y| ≤
      2 * M * volume.real (ball c R) * ((Module.finrank ℝ V : ℝ) * dist c z / R) := by
  have h := one_side hg hb z c hR
  rw [inter_comm, dist_comm, volume_real_ball_eq z hR.le, ← volume_real_ball_eq c hR.le] at h
  have h' := one_side hg hb c z hR
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2,
    (abs_le.mp h').1, (abs_le.mp h').2]

/-- Quantitative mean cancellation, uniform over all translates. -/
theorem integral_fderiv_le {g : V → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hb : ∀ y, ‖g y‖ ≤ M) (c u : V) {R : ℝ} (hR : 0 < R) :
    |∫ y in ball c R, fderiv ℝ g y u| ≤
      2 * M * volume.real (ball c R) * ((Module.finrank ℝ V : ℝ) * ‖u‖ / R) := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_integral_ball hg c u R)).abs
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < |t| := abs_pos.mpr ht
  simp only [slope_def_field, sub_zero, zero_smul, add_zero, abs_div]
  rw [abs_sub_comm, div_le_iff₀ ht']
  refine (integral_ball_sub_le hg.continuous hb c (c + t • u) hR).trans ?_
  rw [dist_self_add_right, norm_smul, Real.norm_eq_abs]
  exact le_of_eq (by ring)

end
end SedenionicHopf.BallDerivative
