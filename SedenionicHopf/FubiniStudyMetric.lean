import SedenionicHopf.FubiniStudyPotential
import SedenionicHopf.LaplacianCalculus
import SedenionicHopf.HolomorphicGauge

/-!
# The actual planar Fubini--Study metric density

The metric density is defined from the real Laplacian of the logarithmic
squared norm. Its Gram formula, positivity, and invariance under a
nonvanishing holomorphic change of homogeneous scale are consequences.
-/

namespace SedenionicHopf.FubiniStudyMetric

open Filter Complex
open scoped Topology

noncomputable section

open ComplexHarmonic FubiniStudyPotential LaplacianCalculus

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal normalized real Laplacian of the homogeneous potential. -/
def metricDensity (F : ℂ → E) (z : ℂ) : ℝ :=
  laplacian (potential F) z / (4 * Real.pi)

/-- The actual density depends only on the local lift. -/
theorem metricDensity_congr {F G : ℂ → E} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    metricDensity F z = metricDensity G z := by
  have hp : potential F =ᶠ[𝓝 z] potential G := by
    filter_upwards [h] with w hw
    simp only [potential, hw]
  exact congrArg (fun x : ℝ => x / (4 * Real.pi)) (laplacian_congr hp)

end Basic

section NormedTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The literal logarithmic norm of a product is the sum of the two potentials. -/
theorem potential_smul {a : ℂ → ℂ} {F : ℂ → E} {z : ℂ}
    (ha : a z ≠ 0) (hF : F z ≠ 0) :
    potential (fun w => a w • F w) z = potential a z + potential F z := by
  simp only [potential, norm_smul, mul_pow]
  exact Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF))

end NormedTarget

section InnerProductTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Gram formula is derived from the actual real second derivatives. -/
theorem metricDensity_eq_gram {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U) (h0 : F z ≠ 0) :
    metricDensity F z =
      (‖deriv F z‖ ^ 2 * ‖F z‖ ^ 2 -
        ‖@inner ℂ E _ (F z) (deriv F z)‖ ^ 2) / (Real.pi * ‖F z‖ ^ 4) := by
  unfold metricDensity laplacian
  rw [laplacian_potential hU hF hz h0]
  have hn : ‖F z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  field_simp [Real.pi_ne_zero, hn]
  ring

/-- The actual density of a nonzero holomorphic lift is nonnegative. -/
theorem metricDensity_nonneg {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hz : z ∈ U) (h0 : F z ≠ 0) :
    0 ≤ metricDensity F z := by
  exact div_nonneg (laplacian_potential_nonneg hU hF hz h0)
    (mul_nonneg (by norm_num) Real.pi_pos.le)

end InnerProductTarget

/-- A nonzero scalar holomorphic lift has zero projective metric density. -/
theorem metricDensity_scalar_eq_zero {a : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hz : z ∈ U) (h0 : a z ≠ 0) :
    metricDensity a z = 0 := by
  rw [metricDensity_eq_gram hU ha hz h0]
  simp [RCLike.inner_apply, norm_mul, Complex.norm_conj, mul_pow]

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonvanishing holomorphic scalar changes the lift but preserves the
actual metric density. Nonvanishing is needed only at the point in question. -/
theorem metricDensity_smul {a : ℂ → ℂ} {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hF : DifferentiableOn ℂ F U)
    (hz : z ∈ U) (ha0 : a z ≠ 0) (hF0 : F z ≠ 0) :
    metricDensity (fun w => a w • F w) z = metricDensity F z := by
  have hca := (ha.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hcF := (hF.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hp : potential (fun w => a w • F w) =ᶠ[𝓝 z]
      (fun w => potential a w + potential F w) := by
    filter_upwards [hca.eventually_ne ha0, hcF.eventually_ne hF0] with w hwa hwF
    exact potential_smul hwa hwF
  unfold metricDensity
  rw [laplacian_congr hp, laplacian_add
    (contDiffAt_potential hU ha hz ha0 2) (contDiffAt_potential hU hF hz hF0 2), add_div]
  change metricDensity a z + metricDensity F z = metricDensity F z
  rw [metricDensity_scalar_eq_zero hU ha hz ha0, zero_add]

/-- In particular, the explicit exponential gauge from Section 20 preserves
the actual metric density. -/
theorem metricDensity_gauge (a : ℝ) {H : ℂ → ℂ} {F : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hH : DifferentiableOn ℂ H U) (hF : DifferentiableOn ℂ F U)
    (hz : z ∈ U) (h0 : F z ≠ 0) :
    metricDensity (HolomorphicGauge.gauge a H F) z = metricDensity F z :=
  metricDensity_smul hU ((hH.const_sub (-(a : ℂ) / 2)).cexp) hF hz
    (Complex.exp_ne_zero _) h0

/-- Two nonzero holomorphic lifts of the same actual projective map have the
same metric density. The local holomorphic scale is constructed as a quotient
of a fixed complex linear functional applied to the two lifts. -/
theorem metricDensity_eq_of_projectivization_eq {F G : ℂ → E} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (hF0 : ∀ w ∈ U, F w ≠ 0) (hG0 : ∀ w ∈ U, G w ≠ 0)
    (hproj : ∀ w (hw : w ∈ U),
      Projectivization.mk ℂ (F w) (hF0 w hw) = Projectivization.mk ℂ (G w) (hG0 w hw))
    (hz : z ∈ U) : metricDensity F z = metricDensity G z := by
  let L : E →L[ℂ] ℂ := innerSL ℂ (F z)
  have hL0 : L (F z) ≠ 0 := by
    change @inner ℂ E _ (F z) (F z) ≠ 0
    exact inner_self_ne_zero.mpr (hF0 z hz)
  have hcont : ContinuousAt (fun w => L (F w)) z :=
    L.continuous.continuousAt.comp ((hF.differentiableAt (hU.mem_nhds hz)).continuousAt)
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ U ∧ L (F w) ≠ 0 := by
    filter_upwards [hU.mem_nhds hz, hcont.eventually_ne hL0] with w hw hw0
    exact ⟨hw, hw0⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hsub : Metric.ball z r ⊆ U := fun w hw => (hball w hw).1
  have hzr : z ∈ Metric.ball z r := by simpa using hr
  let a : ℂ → ℂ := fun w => L (G w) / L (F w)
  have ha : DifferentiableOn ℂ a (Metric.ball z r) :=
    (L.differentiable.comp_differentiableOn (hG.mono hsub)).div
      (L.differentiable.comp_differentiableOn (hF.mono hsub)) (fun w hw => (hball w hw).2)
  have heq : ∀ w ∈ Metric.ball z r, G w = a w • F w := by
    intro w hw
    have hwU := hsub hw
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (G w) (F w)
      (hG0 w hwU) (hF0 w hwU)).mp (hproj w hwU).symm
    have hac : a w = c := by
      dsimp [a]
      rw [← hc]
      simp [map_smul, smul_eq_mul, (hball w hw).2]
    rw [hac]
    exact hc.symm
  have ha0 : a z ≠ 0 := by
    intro haz
    apply hG0 z hz
    rw [heq z hzr, haz, zero_smul]
  have hlocal : G =ᶠ[𝓝 z] (fun w => a w • F w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzr] with w hw
    exact heq w hw
  symm
  calc
    metricDensity G z = metricDensity (fun w => a w • F w) z := metricDensity_congr hlocal
    _ = metricDensity F z := metricDensity_smul Metric.isOpen_ball ha (hF.mono hsub)
      hzr ha0 (hF0 z hz)

end Invariance
end
end SedenionicHopf.FubiniStudyMetric
