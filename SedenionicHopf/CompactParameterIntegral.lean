import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-!
# Smooth dependence of an integral over a compact real interval

All derivatives are actual Fréchet derivatives of the jointly defined
integrand. Compactness supplies the local dominating bounds. An open
neighborhood of the integration cylinder is sufficient; the integrand
need not be smooth outside that neighborhood.
-/

namespace SedenionicHopf.CompactParameterIntegral

open Set Metric MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

universe u

variable {V E : Type u}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The derivative in the first factor of an actual joint function. -/
def partialFDeriv (F : V × ℝ → E) (p : V × ℝ) : V →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ V ℝ)

omit [NormedSpace ℝ V] [CompleteSpace E] in
/-- Joint continuity on the compact integration cylinder gives continuity
of its interval integral on the parameter set. -/
theorem continuousOn_intervalIntegral {U : Set V} {a b : ℝ} (hab : a ≤ b)
    {F : V × ℝ → E} (hF : ContinuousOn F (U ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t : ℝ in a..b, F (x, t)) U := by
  rw [continuousOn_iff_continuous_restrict]
  have hc : Continuous (fun p : U × ℝ =>
      F ((p.1 : V), (projIcc a b hab p.2 : ℝ))) := by
    apply hF.comp_continuous (by fun_prop)
    intro p
    exact ⟨p.1.property, (projIcc a b hab p.2).property⟩
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : U) (t : ℝ) =>
      F ((x : V), (projIcc a b hab t : ℝ))) hc a b
  apply hi.congr
  intro x
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  simp only [projIcc_of_mem hab ht']

variable [FiniteDimensional ℝ V]

omit [CompleteSpace E] in
/-- Differentiation under the actual interval integral. -/
theorem hasFDerivAt_intervalIntegral {U : Set V} {Ω : Set (V × ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {a b : ℝ} (hab : a ≤ b)
    {F : V × ℝ → E} (hF : ContDiffOn ℝ 1 F Ω)
    (hsub : U ×ˢ Icc a b ⊆ Ω) {x : V} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t : ℝ in a..b, F (y, t))
      (∫ t : ℝ in a..b, partialFDeriv F (x, t)) x := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨a₀, ha₀, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r : ℝ := a₀ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrU : closedBall x r ⊆ U := by
    exact (closedBall_subset_ball (show r < a₀ by dsimp [r]; linarith)).trans hball
  have hD : ContinuousOn (partialFDeriv F) Ω := by
    exact (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_comp continuousOn_const
  have hK : IsCompact (closedBall x r ×ˢ Icc a b) :=
    (isCompact_closedBall x r).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hD.mono (fun p hp => hsub ⟨hrU hp.1, hp.2⟩))
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hi {y : V} (hy : y ∈ U) : Integrable (fun t => F (y, t)) μ := by
    have hc : ContinuousOn (fun t => F (y, t)) (Icc a b) := by
      apply hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      intro t ht
      exact hsub ⟨hy, ht⟩
    exact (hc.intervalIntegrable_of_Icc hab).1
  have hDx : ContinuousOn (fun t => partialFDeriv F (x, t)) (Icc a b) := by
    apply hD.comp (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact hsub ⟨hx, ht⟩
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := μ) (F := fun y t => F (y, t))
    (F' := fun y t => partialFDeriv F (y, t)) (bound := fun _ => C) hr
    (by
      filter_upwards [ball_mem_nhds x hr] with y hy
      exact (hi (hrU (ball_subset_closedBall hy))).aestronglyMeasurable)
    (hi hx)
    (hDx.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro y hy
      exact hC (y, t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩)
    (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro y hy
      exact ((hF.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hsub ⟨hrU (ball_subset_closedBall hy), ht.1.le, ht.2⟩))).hasFDerivAt.comp y
          (hasFDerivAt_prodMk_left y t))
  simpa only [intervalIntegral.integral_of_le hab, μ] using hd

/-- Finite-order smoothness of the integral, with no derivative bound
assumed in advance: each bound is obtained from compactness. -/
theorem contDiffOn_intervalIntegral (k : ℕ) {U : Set V} {Ω : Set (V × ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {a b : ℝ} (hab : a ≤ b)
    {F : V × ℝ → E} (hF : ContDiffOn ℝ k F Ω)
    (hsub : U ×ˢ Icc a b ⊆ Ω) :
    ContDiffOn ℝ k (fun x => ∫ t : ℝ in a..b, F (x, t)) U := by
  induction k generalizing E with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_intervalIntegral hab (hF.continuousOn.mono hsub))
  | succ k ih =>
      have hF1 : ContDiffOn ℝ 1 F Ω := hF.of_le (by exact_mod_cast Nat.succ_pos k)
      have hDeriv {x : V} (hx : x ∈ U) :=
        hasFDerivAt_intervalIntegral hU hΩ hab hF1 hsub hx
      have hDk : ContDiffOn ℝ k (partialFDeriv F) Ω := by
        exact (hF.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
      have hIntD := ih (E := V →L[ℝ] E) (F := partialFDeriv F) hDk
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hDeriv hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro h
        norm_cast at h
      · apply hIntD.congr
        intro x hx
        exact (hDeriv hx).fderiv

/-- Smoothness of the actual integral on its parameter domain. -/
theorem contDiffOn_infty_intervalIntegral {U : Set V} {Ω : Set (V × ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {a b : ℝ} (hab : a ≤ b)
    {F : V × ℝ → E} (hF : ContDiffOn ℝ ∞ F Ω)
    (hsub : U ×ˢ Icc a b ⊆ Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t : ℝ in a..b, F (x, t)) U := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_intervalIntegral k hU hΩ hab ((contDiffOn_infty.mp hF) k) hsub

end
end SedenionicHopf.CompactParameterIntegral
