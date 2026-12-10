import SedenionicHopf.AnalyticMetricDeficitPolarization
import SedenionicHopf.FiniteDimensionalHolomorphic

/-!
# Actual uniformly bounded line extensions of the metric deficit

A bounded affine projective chart supplies a concrete holomorphic
polarization of its normalized energy deficit on every complexified real
line. Cauchy--Schwarz and the normalization by the source dimension keep
the bound independent of the target dimension.
-/

namespace SedenionicHopf.AnalyticMetricDeficit

open Complex Metric Set
open scoped Topology ComplexConjugate BigOperators

noncomputable section

/-- A bound for the actual complexified energy deficit of a chart of radius `ρ`. -/
def chartExtensionBound (ρ : ℝ) : ℝ := 1 + 8 * (2 / ρ) ^ 2 / Real.pi

theorem chartExtensionBound_nonneg (ρ : ℝ) : 0 ≤ chartExtensionBound ρ := by
  unfold chartExtensionBound
  positivity

/-- Every direction in a genuine bounded affine chart has an actual
holomorphic extension of the energy deficit. The radius and bound depend
only on the chart radius, and in particular not on the target dimension. -/
theorem exists_bounded_deficit_line_extension {n d : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d)}
    {x : EuclideanSpace ℂ (Fin n)} {e : EuclideanSpace ℂ (Fin d)} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball x ρ)) (he : ‖e‖ = 1)
    (horth : ∀ z ∈ ball x ρ, @inner ℂ _ _ e (g z) = 0)
    (hbound : ∀ z ∈ ball x ρ, ‖g z‖ ≤ (1 : ℝ) / 2)
    (u : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ ≤ 1) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (closedBall 0 (ρ / 4)) ∧
      (∀ t ∈ sphere (0 : ℂ) (ρ / 4), ‖H t‖ ≤ chartExtensionBound ρ) ∧
      ∀ t : ℝ, |t| < ρ / 4 →
        H (t : ℂ) = ((1 - HermitianTraceBound.energyDensity (fun z => e + g z)
          (x + t • u) : ℝ) : ℂ) := by
  let F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d) := fun z => e + g z
  let line : ℂ → EuclideanSpace ℂ (Fin n) := fun t => x + t • u
  let Fl : ℂ → EuclideanSpace ℂ (Fin d) := fun t => F (line t)
  let Dl : Fin n → ℂ → EuclideanSpace ℂ (Fin d) := fun j t =>
    fderiv ℂ F (line t) (EuclideanSpace.single j (1 : ℂ))
  let B : ℝ := 2 / ρ
  let C : ℝ := 8 * B ^ 2 / Real.pi
  let H : ℂ → ℂ := fun t => 1 - (∑ j : Fin n, polarizedMetric Fl (Dl j) t) / (n : ℂ)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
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
  have hDl (j : Fin n) : DifferentiableOn ℂ (Dl j) (ball 0 (ρ / 2)) := by
    have hD : DifferentiableOn ℂ
        (fun z => fderiv ℂ F z (EuclideanSpace.single j (1 : ℂ))) (ball x ρ) :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin d))
        (EuclideanSpace.single j (1 : ℂ))).differentiable.comp_differentiableOn
          hFa.fderiv.differentiableOn
    exact hD.comp hline.differentiableOn hmaps
  have hFnorm (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : ‖Fl t‖ ≤ (3 : ℝ) / 2 := by
    calc
      ‖Fl t‖ ≤ ‖e‖ + ‖g (line t)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [he]; linarith [hbound (line t) (hlimem t ht)]
  have hDnorm (j : Fin n) (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) : ‖Dl j t‖ ≤ B := by
    dsimp [Dl, F, B]
    rw [fderiv_const_add]
    exact norm_fderiv_apply_le_of_chart_bound hρ hg hbound (hlinorm t ht)
      (by simp [EuclideanSpace.norm_single])
  have hden (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) :
      (3 : ℝ) / 4 ≤ ‖polarizedInner Fl Fl t‖ := by
    have htc : ‖conj t‖ ≤ ρ / 2 := by simpa using ht
    exact norm_polarizedInner_affine_lower e (fun s => g (line s)) t he
      (horth (line t) (hlimem t ht)) (horth (line (conj t)) (hlimem _ htc))
      (hbound (line t) (hlimem t ht)) (hbound (line (conj t)) (hlimem _ htc))
  have hmetric (j : Fin n) : DifferentiableOn ℂ (polarizedMetric Fl (Dl j)) (ball 0 (ρ / 2)) := by
    apply differentiableOn_polarizedMetric hFl (hDl j)
    intro t ht heq
    have ht' : ‖t‖ ≤ ρ / 2 := (by simpa only [mem_ball, dist_zero_right] using ht : ‖t‖ < ρ / 2).le
    have hb := hden t ht'
    rw [heq, norm_zero] at hb
    norm_num at hb
  have hH : DifferentiableOn ℂ H (ball 0 (ρ / 2)) :=
    (differentiableOn_const (1 : ℂ)).sub
      ((DifferentiableOn.sum (fun j _ => hmetric j)).div_const (n : ℂ))
  have hmnorm (j : Fin n) (t : ℂ) (ht : ‖t‖ ≤ ρ / 2) :
      ‖polarizedMetric Fl (Dl j) t‖ ≤ C := by
    have htc : ‖conj t‖ ≤ ρ / 2 := by simpa using ht
    exact norm_polarizedMetric_le Fl (Dl j) t (by dsimp [B]; positivity)
      (hFnorm t ht) (hFnorm _ htc) (hDnorm j t ht) (hDnorm j _ htc) (hden t ht)
  refine ⟨H, hH.mono (closedBall_subset_ball (by linarith : ρ / 4 < ρ / 2)), ?_, ?_⟩
  · intro t ht
    have htnorm : ‖t‖ ≤ ρ / 2 := by
      have heq : ‖t‖ = ρ / 4 := by simpa only [mem_sphere, dist_zero_right] using ht
      linarith
    have hs : ‖∑ j : Fin n, polarizedMetric Fl (Dl j) t‖ ≤ (n : ℝ) * C := by
      calc
        _ ≤ ∑ j : Fin n, ‖polarizedMetric Fl (Dl j) t‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, C := Finset.sum_le_sum (fun j _ => hmnorm j t htnorm)
        _ = (n : ℝ) * C := by simp
    calc
      ‖H t‖ ≤ ‖(1 : ℂ)‖ + ‖(∑ j : Fin n, polarizedMetric Fl (Dl j) t) / (n : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + ((n : ℝ) * C) / (n : ℝ) := by
        simp only [norm_one, norm_div, Complex.norm_natCast]
        gcongr
      _ = chartExtensionBound ρ := by rw [mul_div_cancel_left₀ C hnR]; rfl
  · intro t _ht
    have hreal (j : Fin n) : polarizedMetric Fl (Dl j) (t : ℂ) =
        (DirectionalFubiniStudy.directionalMetric F (x + t • u)
          (EuclideanSpace.single j (1 : ℂ)) : ℂ) := by
      simpa only [Fl, Dl, line, DirectionalFubiniStudy.directionalMetric,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)] using polarizedMetric_real Fl (Dl j) t
    dsimp only [H]
    simp_rw [hreal]
    simp only [HermitianTraceBound.energyDensity, F]
    push_cast
    rfl

end
end SedenionicHopf.AnalyticMetricDeficit
