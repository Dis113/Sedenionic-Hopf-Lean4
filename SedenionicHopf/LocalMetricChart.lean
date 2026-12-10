import SedenionicHopf.ProjectiveMetric

/-!
# Local affine charts for Lemma 20.8

Only the metric on the given ball is bounded. A bound by L² times the
flat metric shrinks the available chart radius by the factor L. No
choice of a lift outside this ball enters the chart construction.
-/

namespace SedenionicHopf.LocalMetricChart

open Metric Set Filter UniformProjectiveChart ProjectiveMetric
open scoped Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : V → Projectivization ℂ E} {x : V} {L : ℝ}

private theorem projector_derivative (hL : 0 < L) (hf : ProjectiveHolomorphic.HasHolomorphicLiftAt f x)
    (hm : ∀ u : V, projectiveDirectionalMetric f x u ≤ L ^ 2 * ‖u‖ ^ 2) (e : E) :
    ‖fderiv ℝ (fun y => lineProjection (f y) e) x‖ ≤ 2 * Real.sqrt Real.pi * L * ‖e‖ := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := hf
  have heq : (fun y => lineProjection (f y) e) =ᶠ[𝓝 x]
      (fun y => vectorProjection (F y) e) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← hrep y hy, lineProjection_mk]
  have hd := hF.differentiableAt (hU.mem_nhds hx)
  rw [heq.fderiv_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [fderiv_vectorProjection_apply (hd.restrictScalars ℝ) (h0 x hx),
    hd.fderiv_restrictScalars ℝ]
  have hv : 0 < ‖F x‖ := norm_pos_iff.mpr (h0 x hx)
  have h : ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 / (Real.pi * ‖F x‖ ^ 2) ≤
      L ^ 2 * ‖u‖ ^ 2 := by
    rw [← show projectiveDirectionalMetric f x u =
        ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 / (Real.pi * ‖F x‖ ^ 2) by
          rw [projectiveDirectionalMetric_eq_of_lift hU hx hF h0 hrep,
            DirectionalFubiniStudy.directionalMetric, ← horizontal_gram _ _ (h0 x hx)]
          field_simp
          ring]
    exact hm u
  have hh : ‖horizontal (F x) (fderiv ℂ F x u)‖ / ‖F x‖ ≤ Real.sqrt Real.pi * L * ‖u‖ := by
    apply (div_le_iff₀ hv).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by ring)
  calc
    ‖projectionDifferential (F x) (fderiv ℂ F x u) e‖ ≤
        2 * (‖horizontal (F x) (fderiv ℂ F x u)‖ / ‖F x‖) * ‖e‖ :=
      norm_projectionDifferential_le _ _ _ (h0 x hx)
    _ ≤ 2 * (Real.sqrt Real.pi * L * ‖u‖) * ‖e‖ := by gcongr
    _ = 2 * Real.sqrt Real.pi * L * ‖e‖ * ‖u‖ := by ring

/-- A centered affine chart for a local metric upper bound, uniform in
the dimensions of the source and target. -/
theorem exists_chart (hL : 0 < L)
    (hf : ∀ y ∈ ball x (chartRadius / L), ProjectiveHolomorphic.HasHolomorphicLiftAt f y)
    (hm : ∀ y ∈ ball x (chartRadius / L), ∀ u : V, projectiveDirectionalMetric f y u ≤
      L ^ 2 * ‖u‖ ^ 2) :
    ∃ (e : E) (g : V → E), ‖e‖ = 1 ∧
      DifferentiableOn ℂ g (ball x (chartRadius / L)) ∧ g x = 0 ∧
      (∀ z ∈ ball x (chartRadius / L), @inner ℂ E _ e (g z) = 0) ∧
      (∀ z ∈ ball x (chartRadius / L), ‖g z‖ ≤ (1 : ℝ) / 2) ∧
      ∃ h0 : ∀ z ∈ ball x (chartRadius / L), e + g z ≠ 0,
        ∀ z (hz : z ∈ ball x (chartRadius / L)),
          Projectivization.mk ℂ (e + g z) (h0 z hz) = f z := by
  obtain ⟨e, he, heline⟩ := exists_unit_vector_in_line (f x)
  let g : V → E := fun z => normalizedProjection (f z) e - e
  have hclose (z : V) (hz : z ∈ ball x (chartRadius / L)) :
      ‖lineProjection (f z) e - e‖ ≤ (1 : ℝ) / 8 := by
    have hx := mem_ball_self (x := x) (div_pos chartRadius_pos hL)
    have hfix : lineProjection (f x) e = e := (lineProjection_apply_eq_self_iff _ _).mpr heline
    have hd := (mem_ball_iff_norm.mp hz).le
    have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      _ = ‖lineProjection (f z) e - lineProjection (f x) e‖ := by rw [hfix]
      _ ≤ 2 * Real.sqrt Real.pi * L * ‖e‖ * ‖z - x‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun y hy => differentiableAt_lineProjection_apply (hf y hy) e)
          (fun y hy => projector_derivative hL (hf y hy) (hm y hy) e)
          (convex_ball x _) hx hz
      _ ≤ 2 * Real.sqrt Real.pi * L * ‖e‖ * (chartRadius / L) := by gcongr
      _ = (1 : ℝ) / 8 := by rw [he, chartRadius]; field_simp; ring
  have hden (z : V) (hz : z ∈ ball x (chartRadius / L)) :
      @inner ℂ E _ e (lineProjection (f z) e) ≠ 0 :=
    inner_ne_zero_of_norm_sub_le he (hclose z hz)
  have hg : DifferentiableOn ℂ (fun z => normalizedProjection (f z) e)
      (ball x (chartRadius / L)) := by
    intro z hz
    obtain ⟨U, hU, hzU, F, hF, h0, hrep⟩ := hf z hz
    have hLF (y : V) (hyU : y ∈ U) (hyB : y ∈ ball x (chartRadius / L)) :
        @inner ℂ E _ e (F y) ≠ 0 := by
      apply inner_ne_zero_of_projection (h0 y hyU)
      rw [hrep y hyU]
      exact hden y hyB
    have hdF := hF.differentiableAt (hU.mem_nhds hzU)
    have hd := (((innerSL ℂ e).differentiableAt.comp z hdF).inv (hLF z hzU hz)).smul hdF
    have heq : (fun y => normalizedProjection (f y) e) =ᶠ[𝓝 z]
        (fun y => (@inner ℂ E _ e (F y))⁻¹ • F y) := by
      filter_upwards [hU.mem_nhds hzU, isOpen_ball.mem_nhds hz] with y hyU hyB
      rw [← hrep y hyU]
      exact normalizedProjection_mk (h0 y hyU) (hLF y hyU hyB)
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  have hsum (z : V) : e + g z = normalizedProjection (f z) e := by dsimp [g]; abel
  refine ⟨e, g, he, hg.sub_const e, ?_, ?_, ?_, ?_⟩
  · simp [g, normalizedProjection_center he heline]
  · intro z hz
    simp [g, inner_sub_right, inner_normalizedProjection _ _ (hden z hz),
      inner_self_eq_norm_sq_to_K, he]
  · intro z hz
    exact norm_normalizedProjection_sub_le he (hclose z hz)
  · have h0 : ∀ z ∈ ball x (chartRadius / L), e + g z ≠ 0 := by
      intro z hz
      rw [hsum]
      exact normalizedProjection_ne_zero _ _ (hden z hz)
    refine ⟨h0, ?_⟩
    intro z hz
    simpa only [hsum] using projectivization_normalizedProjection (f z) e (hden z hz)

end
end SedenionicHopf.LocalMetricChart
