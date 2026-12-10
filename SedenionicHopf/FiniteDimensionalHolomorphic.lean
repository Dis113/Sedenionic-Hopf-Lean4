import SedenionicHopf.CauchyPolydiskPowerSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Holomorphic maps in finite dimension have actual Fréchet power series

This derives analyticity from complex differentiability on an open set.  The
proof uses the actual polydisk Cauchy formula and the Banach algebra kernel
construction, without assuming power series as additional local data.
-/

namespace SedenionicHopf.FiniteDimensionalHolomorphic

open Complex Metric Set CauchyPolydisk
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem differentiable_cons_left {n : ℕ} (w : Space n) :
    Differentiable ℂ (fun ζ : ℂ => (Fin.cons ζ w : Space (n + 1))) := by
  apply differentiable_pi.mpr
  intro j
  exact Fin.cases differentiable_id (fun _ => differentiable_const _) j

private theorem differentiable_cons_right {n : ℕ} (ζ : ℂ) :
    Differentiable ℂ (fun w : Space n => (Fin.cons ζ w : Space (n + 1))) := by
  apply differentiable_pi.mpr
  intro j
  exact Fin.cases (differentiable_const _) (fun j => differentiable_apply j) j

/-- Repeated one variable Cauchy formulas reproduce an actual holomorphic
input on the interior of a closed polydisk. -/
theorem projection_eq (n : ℕ) {R : ℝ} {f : Space n → E}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f (closedPolydisk n R))
    {z : Space n} (hz : z ∈ polydisk n R) :
    CauchyPolydisk.projection n R f z = f z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let a : ℂ → E := fun ζ => f (Fin.cons ζ (Fin.tail z))
      have ha : DifferentiableOn ℂ a (closedBall 0 R) := by
        apply hf.comp (differentiable_cons_left (Fin.tail z)).differentiableOn
        intro ζ hζ
        exact mem_closedPolydisk_cons.mpr
          ⟨by simpa only [mem_closedBall, dist_zero_right] using hζ,
            polydisk_subset_closedPolydisk n R (tail_mem_polydisk hz)⟩
      have heq : CauchyPolydisk.projection (n + 1) R f z =
          CauchyProjection.projection R a (z 0) := by
        rw [CauchyPolydisk.projection_succ]
        simp only [CauchyProjection.projection]
        congr 1
        apply circleIntegral.integral_congr hR
        intro ζ hζ
        change (ζ - z 0)⁻¹ • projection n R (fun w => f (Fin.cons ζ w)) (Fin.tail z) =
          (ζ - z 0)⁻¹ • f (Fin.cons ζ (Fin.tail z))
        congr 1
        apply ih
        · apply hf.comp (differentiable_cons_right ζ).differentiableOn
          intro w hw
          exact mem_closedPolydisk_cons.mpr
            ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hζ), hw⟩
        · exact tail_mem_polydisk hz
      rw [heq, CauchyProjection.projection_eq_of_differentiableOn ha]
      · change f (Fin.cons (z 0) (Fin.tail z)) = f z
        rw [Fin.cons_self_tail]
      · simpa only [mem_ball, dist_zero_right] using hz 0

/-- Analyticity follows from actual differentiability on a closed polydisk,
at every point in its interior. -/
theorem analyticOnNhd_polydisk (n : ℕ) {R : ℝ} {f : Space n → E}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f (closedPolydisk n R)) :
    AnalyticOnNhd ℂ f (polydisk n R) := by
  have ha := CauchyPolydiskPowerSeries.analyticOnNhd_projection n hR hf.continuousOn
  intro z hz
  apply (ha z hz).congr
  filter_upwards [(CauchyPolydiskAnalytic.isOpen_polydisk n R).mem_nhds hz] with w hw
  exact projection_eq n hR hf hw

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A complex differentiable map on an open neighborhood in a finite
dimensional source has an actual Fréchet power series at the center. -/
theorem analyticAt_of_differentiableOn {U : Set V} (hU : IsOpen U)
    {f : V → E} (hf : DifferentiableOn ℂ f U) {x : V} (hx : x ∈ U) :
    AnalyticAt ℂ f x := by
  let e : V ≃L[ℂ] Space (Module.finrank ℂ V) := (Module.finBasis ℂ V).equivFunL
  let A : Space (Module.finrank ℂ V) → V := fun w => x + e.symm w
  have hA : Differentiable ℂ A := (differentiable_const x).add e.symm.differentiable
  have hAx : A 0 = x := by simp [A]
  have hN : A ⁻¹' U ∈ 𝓝 (0 : Space (Module.finrank ℂ V)) :=
    (hA.continuous.isOpen_preimage U hU).mem_nhds (by simpa only [mem_preimage, hAx] using hx)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hN
  have hr : 0 < R / 2 := half_pos hR
  have hpoly : closedPolydisk (Module.finrank ℂ V) (R / 2) ⊆ A ⁻¹' U := by
    intro w hw
    apply hsub
    have hn : ‖w‖ ≤ R / 2 := (pi_norm_le_iff_of_nonneg hr.le).mpr hw
    simpa only [mem_ball, dist_zero_right] using hn.trans_lt (half_lt_self hR)
  have hF : DifferentiableOn ℂ (fun w => f (A w))
      (closedPolydisk (Module.finrank ℂ V) (R / 2)) :=
    hf.comp hA.differentiableOn hpoly
  have hz : (0 : Space (Module.finrank ℂ V)) ∈
      polydisk (Module.finrank ℂ V) (R / 2) := by intro j; simpa using hr
  have ha : AnalyticAt ℂ (fun w => f (A w)) 0 :=
    analyticOnNhd_polydisk _ hr.le hF 0 hz
  have hb : AnalyticAt ℂ (fun y : V => e (y - x)) x :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hc := ha.comp_of_eq hb (by simp)
  have heq : (fun y : V => f (A (e (y - x)))) = f := by
    funext y
    simp only [A, ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    abel
  simpa only [Function.comp_def, heq] using hc

/-- On every open set in a finite dimensional complex source, holomorphicity
implies Fréchet analyticity without any extra regularity hypothesis. -/
theorem analyticOnNhd_of_differentiableOn {U : Set V} (hU : IsOpen U)
    {f : V → E} (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U :=
  fun _ hx => analyticAt_of_differentiableOn hU hf hx

end
end SedenionicHopf.FiniteDimensionalHolomorphic
