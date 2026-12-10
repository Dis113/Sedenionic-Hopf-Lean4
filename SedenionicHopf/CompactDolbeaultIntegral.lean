import SedenionicHopf.CompactParameterIntegral
import SedenionicHopf.DolbeaultDerivative

/-! # Antiholomorphic differentiation of compact parameter integrals -/

namespace SedenionicHopf.CompactDolbeaultIntegral

open Set Metric MeasureTheory
open scoped Topology ContDiff
open CompactParameterIntegral DolbeaultDerivative

noncomputable section

universe u
variable {V E : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [IsScalarTower ℝ ℂ V] in
/-- The actual antiholomorphic derivative commutes with the compact
interval integral under joint real `C¹` regularity. -/
theorem dbar_intervalIntegral {U : Set V} {Ω : Set (V × ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {a b : ℝ} (hab : a ≤ b)
    {F : V × ℝ → E} (hF : ContDiffOn ℝ 1 F Ω)
    (hsub : U ×ˢ Icc a b ⊆ Ω) {x : V} (hx : x ∈ U) (u : V) :
    dbar (fun y => ∫ t : ℝ in a..b, F (y, t)) x u =
      ∫ t : ℝ in a..b, dbar (fun y => F (y, t)) x u := by
  have hD : ContinuousOn (partialFDeriv F) Ω :=
    (hF.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_comp continuousOn_const
  have hc : ContinuousOn (fun t => partialFDeriv F (x, t)) (Icc a b) := by
    apply hD.comp (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact hsub ⟨hx, ht⟩
  have hi : IntervalIntegrable (fun t => partialFDeriv F (x, t)) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  unfold dbar
  rw [(hasFDerivAt_intervalIntegral hU hΩ hab hF hsub hx).fderiv,
    ← (dbarLinear u).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  have hd := ((hF.differentiableOn (by norm_num)).differentiableAt
    (hΩ.mem_nhds (hsub ⟨hx, ht'⟩))).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x t)
  exact congrArg (dbarLinear u) hd.fderiv.symm

end
end SedenionicHopf.CompactDolbeaultIntegral
