import SedenionicHopf.UniformProjectiveRadius
import SedenionicHopf.HermitianTraceBound
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Actual analytic metric expressions in a bounded projective chart

The derivative estimate is a Cauchy estimate on the actual bounded
holomorphic chart. Its constant does not contain the target dimension.
-/

namespace SedenionicHopf.AnalyticMetricDeficit

open Set Metric Complex
open scoped Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]

section Cauchy

variable [NormedSpace ℂ V] [NormedSpace ℂ E]

/-- A bounded holomorphic chart has uniformly bounded actual derivatives
on the inner half ball, by the one-variable Cauchy estimate. -/
theorem norm_fderiv_apply_le_of_chart_bound {g : V → E} {x z u : V} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball x ρ))
    (hbound : ∀ w ∈ ball x ρ, ‖g w‖ ≤ (1 : ℝ) / 2)
    (hz : ‖z - x‖ ≤ ρ / 2) (hu : ‖u‖ ≤ 1) :
    ‖fderiv ℂ g z u‖ ≤ 2 / ρ := by
  let line : ℂ → V := fun t => z + t • u
  have hline : Differentiable ℂ line := (differentiable_id.smul_const u).const_add z
  have hmaps : MapsTo line (closedBall 0 (ρ / 4)) (ball x ρ) := by
    intro t ht
    have ht' : ‖t‖ ≤ ρ / 4 := by simpa only [mem_closedBall, dist_zero_right] using ht
    rw [mem_ball_iff_norm]
    have hsplit : line t - x = (z - x) + t • u := by dsimp [line]; abel
    rw [hsplit]
    calc
      ‖z - x + t • u‖ ≤ ‖z - x‖ + ‖t • u‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 4 := by rw [norm_smul]; gcongr; nlinarith [norm_nonneg t]
      _ < ρ := by linarith
  have hgd : DifferentiableOn ℂ (g ∘ line) (closedBall 0 (ρ / 4)) :=
    hg.comp hline.differentiableOn hmaps
  have hd : HasDerivAt line u 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
  have hzB : z ∈ ball x ρ := by rw [mem_ball_iff_norm]; linarith
  have hderiv : deriv (g ∘ line) 0 = fderiv ℂ g z u := by
    have hdz : HasFDerivAt g (fderiv ℂ g z) (line 0) := by
      simpa [line] using (hg.differentiableAt (isOpen_ball.mem_nhds hzB)).hasFDerivAt
    exact (hdz.comp_hasDerivAt 0 hd).deriv
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < ρ / 4 by positivity)
    ((hgd.mono closure_ball_subset_closedBall).diffContOnCl)
    (fun t ht => hbound (line t) (hmaps (sphere_subset_closedBall ht)))
  rw [hderiv] at hb
  calc
    ‖fderiv ℂ g z u‖ ≤ (1 : ℝ) / 2 / (ρ / 4) := hb
    _ = 2 / ρ := by ring

end Cauchy

section RealAnalytic

variable [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
variable [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [CompleteSpace E] in
/-- The real inner product of two actual real analytic functions is
real analytic, by its continuous bilinear power series. -/
theorem analyticAt_real_inner {f g : V → E} {x : V}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => @inner ℝ E _ (f z) (g z)) x := by
  exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (f x, g x)).comp
    (f := fun z : V => (f z, g z))
    (hf.prod hg)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [CompleteSpace E] in
/-- Squared Hilbert norms are actual real analytic functions. -/
theorem analyticAt_norm_sq {f : V → E} {x : V} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => ‖f z‖ ^ 2) x := by
  simpa only [real_inner_self_eq_norm_sq] using analyticAt_real_inner hf hf

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [CompleteSpace E] in
/-- The squared modulus of a complex Hilbert pairing is real analytic.
Both its real and imaginary parts are actual real bilinear pairings. -/
theorem analyticAt_complex_inner_norm_sq {f g : V → E} {x : V}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => ‖@inner ℂ E _ (f z) (g z)‖ ^ 2) x := by
  have hI : AnalyticAt ℝ (fun z => Complex.I • f z) x :=
    (analyticAt_const (v := Complex.I)).fun_smul hf
  have hr := analyticAt_real_inner hf hg
  have hi := analyticAt_real_inner hI hg
  convert (hr.fun_pow 2).add (hi.fun_pow 2) using 1
  ext z
  change ‖@inner ℂ E _ (f z) (g z)‖ ^ 2 =
    (@inner ℂ E _ (f z) (g z)).re ^ 2 + (@inner ℂ E _ (Complex.I • f z) (g z)).re ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, inner_smul_left]
  simp [Complex.mul_re, pow_two]

/-- The actual directional Fubini--Study Gram expression of a nonzero
holomorphic analytic lift is real analytic. -/
theorem analyticAt_directionalMetric {F : V → E} {x : V}
    (hF : AnalyticAt ℂ F x) (h0 : F x ≠ 0) (u : V) :
    AnalyticAt ℝ (fun z => DirectionalFubiniStudy.directionalMetric F z u) x := by
  have hFr : AnalyticAt ℝ F x := hF.restrictScalars
  have hD : AnalyticAt ℂ (fun z => fderiv ℂ F z u) x :=
    ((ContinuousLinearMap.apply ℂ E u).analyticAt (fderiv ℂ F x)).comp
      (f := fderiv ℂ F) hF.fderiv
  have hDr : AnalyticAt ℝ (fun z => fderiv ℂ F z u) x := hD.restrictScalars
  have hnorm := analyticAt_norm_sq hFr
  have hnum := ((analyticAt_norm_sq hDr).mul hnorm).sub
    (analyticAt_complex_inner_norm_sq hFr hDr)
  have hden : AnalyticAt ℝ (fun z => Real.pi * ‖F z‖ ^ 4) x := by
    convert (analyticAt_const (v := Real.pi)).mul (hnorm.fun_pow 2) using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  exact hnum.div hden
    (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 4 (norm_ne_zero_iff.mpr h0)))

end RealAnalytic

section Energy

variable {n : ℕ} [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The literal normalized energy deficit of a nonzero analytic lift
has an actual real multivariate power series. -/
theorem analyticAt_energyDeficit
    {F : EuclideanSpace ℂ (Fin n) → E} {x : EuclideanSpace ℂ (Fin n)}
    (hF : AnalyticAt ℂ F x) (h0 : F x ≠ 0) :
    AnalyticAt ℝ (fun z => 1 - HermitianTraceBound.energyDensity F z) x := by
  have hs : AnalyticAt ℝ
      (fun z => ∑ j : Fin n, DirectionalFubiniStudy.directionalMetric F z
        (EuclideanSpace.single j (1 : ℂ))) x :=
    Finset.univ.analyticAt_sum (fun j _ => analyticAt_directionalMetric hF h0 _)
  have hdiv : AnalyticAt ℝ (fun z =>
      (∑ j : Fin n, DirectionalFubiniStudy.directionalMetric F z
        (EuclideanSpace.single j (1 : ℂ))) / (n : ℝ)) x := by
    simpa only [div_eq_mul_inv] using hs.fun_mul (analyticAt_const (v := (n : ℝ)⁻¹))
  exact analyticAt_const.sub hdiv

end Energy

end

end SedenionicHopf.AnalyticMetricDeficit
