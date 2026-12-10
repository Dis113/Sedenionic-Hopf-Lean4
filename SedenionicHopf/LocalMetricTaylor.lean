import SedenionicHopf.LocalMetricChart
import SedenionicHopf.AnalyticMetricDeficitChart
import SedenionicHopf.AnalyticMetricDeficitTaylor
import SedenionicHopf.EuclideanWirtinger

/-!
# Taylor control of signed directional metric errors for Lemma 20.8

Polarizing the directional Gram formula before averaging bounds the
error in each direction separately. Both the derivative estimate and
the real Taylor series require only local hypotheses.
-/

namespace SedenionicHopf.LocalMetricTaylor

open Metric Set EuclideanWirtinger UniformProjectiveChart ProjectiveMetric
  AnalyticMetricDeficit
open scoped Topology ComplexConjugate

noncomputable section

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {x : Source n}

/-- Local holomorphicity suffices for real analyticity of the signed error. -/
theorem analytic_error (hf : ProjectiveHolomorphic.HasHolomorphicLiftAt f x) (v : Source n) :
    AnalyticAt ℝ (fun y => projectiveDirectionalMetric f y v - ‖v‖ ^ 2) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := hf
  have ha := analyticAt_directionalMetric
    (FiniteDimensionalHolomorphic.analyticAt_of_differentiableOn hU hF hx) (h0 x hx) v
  apply (ha.sub (analyticAt_const (v := ‖v‖ ^ 2))).congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact congrArg (fun t : ℝ => t - ‖v‖ ^ 2)
    (projectiveDirectionalMetric_eq_of_lift hU hy hF h0 hrep v).symm

private theorem line_extension
    {g : Source n → Source d} {e : Source d} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball x ρ)) (he : ‖e‖ = 1)
    (horth : ∀ z ∈ ball x ρ, @inner ℂ _ _ e (g z) = 0)
    (hbound : ∀ z ∈ ball x ρ, ‖g z‖ ≤ (1 : ℝ) / 2)
    (v : Source n) (hv : ‖v‖ ≤ 1) (u : Source n) (hu : ‖u‖ ≤ 1) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (closedBall 0 (ρ / 4)) ∧
      (∀ t ∈ sphere (0 : ℂ) (ρ / 4), ‖H t‖ ≤ chartExtensionBound ρ) ∧
      ∀ t : ℝ, |t| < ρ / 4 →
        H (t : ℂ) = ((DirectionalFubiniStudy.directionalMetric (fun z => e + g z)
          (x + t • u) v - ‖v‖ ^ 2 : ℝ) : ℂ) := by
  let F : Source n → Source d := fun z => e + g z
  let line : ℂ → Source n := fun t => x + t • u
  let Fl : ℂ → Source d := fun t => F (line t)
  let Dl : ℂ → Source d := fun t => fderiv ℂ F (line t) v
  let B : ℝ := 2 / ρ
  let C : ℝ := 8 * B ^ 2 / Real.pi
  let H : ℂ → ℂ := fun t => polarizedMetric Fl Dl t - ((‖v‖ ^ 2 : ℝ) : ℂ)
  have hline : Differentiable ℂ line := (differentiable_id.smul_const u).const_add x
  have hlinorm (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : ‖line t - x‖ ≤ ρ / 2 := by
    simp only [line, add_sub_cancel_left, norm_smul]
    calc
      ‖t‖ * ‖u‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg t)
      _ ≤ ρ / 2 := by simpa using ht
  have hlimem (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : line t ∈ ball x ρ := by
    rw [mem_ball_iff_norm]
    exact (hlinorm t ht).trans_lt (by linarith)
  have hmaps : MapsTo line (ball 0 (ρ / 2)) (ball x ρ) := by
    intro t ht
    exact hlimem t (by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp ht).le)
  have hF : DifferentiableOn ℂ F (ball x ρ) := (differentiableOn_const e).add hg
  have hFa : AnalyticOnNhd ℂ F (ball x ρ) :=
    FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn isOpen_ball hF
  have hFl : DifferentiableOn ℂ Fl (ball 0 (ρ / 2)) :=
    hF.comp hline.differentiableOn hmaps
  have hDl : DifferentiableOn ℂ Dl (ball 0 (ρ / 2)) := by
    have hD : DifferentiableOn ℂ
        (fun z => fderiv ℂ F z v) (ball x ρ) :=
      (ContinuousLinearMap.apply ℂ (Source d)
        v).differentiable.comp_differentiableOn
          hFa.fderiv.differentiableOn
    exact hD.comp hline.differentiableOn hmaps
  have hFnorm (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : ‖Fl t‖ ≤ (3 : ℝ) / 2 := by
    calc
      ‖Fl t‖ ≤ ‖e‖ + ‖g (line t)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [he]; linarith [hbound (line t) (hlimem t ht)]
  have hDnorm (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : ‖Dl t‖ ≤ B := by
    dsimp [Dl, F, B]
    rw [fderiv_const_add]
    exact norm_fderiv_apply_le_of_chart_bound hρ hg hbound (hlinorm t ht)
      hv
  have hden (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) :
      (3 : ℝ) / 4 ≤ ‖polarizedInner Fl Fl t‖ := by
    have htc : ‖conj t‖ ≤ ρ / 2 := by simpa using ht
    exact norm_polarizedInner_affine_lower e (fun s => g (line s)) t he
      (horth (line t) (hlimem t ht)) (horth (line (conj t)) (hlimem _ htc))
      (hbound (line t) (hlimem t ht)) (hbound (line (conj t)) (hlimem _ htc))
  have hmetric : DifferentiableOn ℂ (polarizedMetric Fl Dl) (ball 0 (ρ / 2)) := by
    apply differentiableOn_polarizedMetric hFl hDl
    intro t ht heq
    have ht' : ‖t‖ ≤ ρ / 2 := (by simpa only [mem_ball, dist_zero_right] using ht : ‖t‖ < ρ / 2).le
    have hb := hden t ht'
    rw [heq, norm_zero] at hb
    norm_num at hb
  have hH : DifferentiableOn ℂ H (ball 0 (ρ / 2)) :=
    hmetric.sub_const _
  have hmnorm (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) :
      ‖polarizedMetric Fl Dl t‖ ≤ C := by
    have htc : ‖conj t‖ ≤ ρ / 2 := by simpa using ht
    exact norm_polarizedMetric_le Fl Dl t (by dsimp [B]; positivity)
      (hFnorm t ht) (hFnorm _ htc) (hDnorm t ht) (hDnorm _ htc) (hden t ht)
  refine ⟨H, hH.mono (closedBall_subset_ball (by linarith : ρ / 4 < ρ / 2)), ?_, ?_⟩
  · intro t ht
    have htnorm : ‖t‖ ≤ ρ / 2 := by
      have heq : ‖t‖ = ρ / 4 := by simpa only [mem_sphere, dist_zero_right] using ht
      linarith
    have hw : ‖((‖v‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) hv
    calc
      ‖H t‖ ≤ ‖polarizedMetric Fl Dl t‖ + ‖((‖v‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ C + 1 := add_le_add (hmnorm t htnorm) hw
      _ = chartExtensionBound ρ := add_comm _ _
  · intro t _ht
    have hreal : polarizedMetric Fl Dl (t : ℂ) =
        (DirectionalFubiniStudy.directionalMetric F (x + t • u) v : ℂ) := by
      simpa only [Fl, Dl, line, DirectionalFubiniStudy.directionalMetric,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)] using polarizedMetric_real Fl Dl t
    rw [Complex.ofReal_sub]
    exact congrArg (fun z : ℂ => z - ((‖v‖ ^ 2 : ℝ) : ℂ)) hreal

/-- The actual multivariate Taylor series of the signed directional
error, with remainder uniform in the target dimension. At the outer
allowed radius the remainder is at most twice the chart bound times 2⁻ᵏ. -/
theorem exists_series {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ ball x (chartRadius / L), ProjectiveHolomorphic.HasHolomorphicLiftAt f y)
    (hm : ∀ y ∈ ball x (chartRadius / L), ∀ u : Source n,
      projectiveDirectionalMetric f y u ≤ L ^ 2 * ‖u‖ ^ 2)
    (v : Source n) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    ∃ p : FormalMultilinearSeries ℝ (Source n) ℝ,
      HasFPowerSeriesAt (fun y => projectiveDirectionalMetric f y v - ‖v‖ ^ 2) p x ∧
      ∀ h : Source n, ‖h‖ ≤ (chartRadius / L) / 8 →
        ‖(projectiveDirectionalMetric f (x + h) v - ‖v‖ ^ 2) - p.partialSum k h‖ ≤
          2 * chartExtensionBound (chartRadius / L) * ((chartRadius / L) / 4)⁻¹ ^ k * ‖h‖ ^ k := by
  let ρ := chartRadius / L
  have hρ : 0 < ρ := div_pos chartRadius_pos hL
  obtain ⟨p, hp⟩ := analytic_error (hf x (mem_ball_self hρ)) v
  obtain ⟨e, g, he, hg, _hg0, horth, hbound, h0, hrep⟩ :=
    LocalMetricChart.exists_chart hL hf hm
  have hline : ∀ u : Source n, ‖u‖ ≤ 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (closedBall 0 (ρ / 4)) ∧
      (∀ z ∈ sphere (0 : ℂ) (ρ / 4), ‖H z‖ ≤ chartExtensionBound ρ) ∧
      ∀ t : ℝ, |t| < ρ / 4 → H (t : ℂ) =
        ((projectiveDirectionalMetric f (x + t • u) v - ‖v‖ ^ 2 : ℝ) : ℂ) := by
    intro u hu
    obtain ⟨H, hH, hB, hreal⟩ := line_extension hρ hg he horth hbound v hv u hu
    refine ⟨H, hH, hB, ?_⟩
    intro t ht
    have hmem : x + t • u ∈ ball x ρ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖u‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg t)
        _ < ρ := by linarith
    rw [hreal t ht, projectiveDirectionalMetric_eq_of_lift isOpen_ball hmem
      ((differentiableOn_const e).add hg) h0 hrep]
  refine ⟨p, hp, ?_⟩
  intro h hh
  apply norm_sub_partialSum_le_of_bounded_line_extensions hp
    (chartExtensionBound_nonneg _) (div_pos hρ (by norm_num)) hline k
  change ‖h‖ ≤ ρ / 4 / 2
  rw [div_div, show (4 : ℝ) * 2 = 8 by norm_num]
  exact hh

end
end SedenionicHopf.LocalMetricTaylor
