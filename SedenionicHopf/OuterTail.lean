import SedenionicHopf.OuterTests
import SedenionicHopf.OuterProjectionSupport
import SedenionicHopf.PacketConvolution
import SedenionicHopf.PacketTube

/-!
# The tail half-plane with the two window widths restored
-/

namespace SedenionicHopf.OuterTail

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterProjectionSupport OuterProjectionFourier Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

open private OuterProjection.cut OuterProjection.cut_ae from SedenionicHopf.OuterProjection
open private OuterTree.integral_sq from SedenionicHopf.OuterTreePlancherel

open scoped Classical

def tubeEnergy (R : ℝ) (a : L²) (θ x : E) :=
  PacketConvolution.conv (tube R θ) (fun z => ‖a z‖ ^ 2) x

def tail (R r M : ℝ) (f a : L²) (θ : E) : ℝ :=
  if a = 0 then 0 else
    ∫ ξ in {ξ | r - (M+2)/R ≤ ⟪ξ,θ⟫}, ‖fourier f ξ‖^2

variable {R r M : ℝ} {f a b : L²} {θ : E}

theorem tube_nonneg (hR : 1 ≤ R) (a : L²) (θ x : E) : 0 ≤ tubeEnergy R a θ x :=
  PacketConvolution.nonneg (PacketTube.tube_nonneg hR θ) (fun _ => sq_nonneg _) x

theorem tube_measurable (hR : 1 ≤ R) (a : L²) (θ : E) : Measurable (tubeEnergy R a θ) :=
  PacketConvolution.measurable (PacketTube.continuous_tube hR θ).measurable
    ((Lp.stronglyMeasurable a).measurable.norm.pow_const 2)

private theorem measurable (R r M : ℝ) (θ : E) :
    MeasurableSet {ξ | r - (M+2)/R ≤ ⟪ξ,θ⟫} :=
  (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

def restrict (R r M : ℝ) (f a : L²) (θ : E) : L² :=
  if a = 0 then 0 else fourier.symm (OuterProjection.cut (measurable R r M θ) (fourier f))

theorem integral_restrict (R r M : ℝ) (f a : L²) (θ : E) :
    (∫ x, ‖restrict R r M f a θ x‖^2) = tail R r M f a θ := by
  rw [OuterTree.integral_sq,restrict,tail]
  split
  · simp
  rw [fourier.symm.norm_map,← OuterTree.integral_sq,← integral_indicator (measurable R r M θ)]
  apply integral_congr_ae
  filter_upwards [OuterProjection.cut_ae (measurable R r M θ) (fourier f)] with ξ h
  rw [h]
  simp only [Set.indicator]
  split <;> simp

/-- Restricting the test in frequency preserves its pairing with any
correction supported above the indicated threshold. -/
theorem pairing (hs : Supported θ (r - (M+2)/R) b) (ha : a = 0 → b = 0) :
    (∫ x, f x * conj (b x)) = ∫ x, restrict R r M f a θ x * conj (b x) := by
  have he (u : L²) : (∫ x, u x * conj (b x)) = (inner b u : ℂ) := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply']
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [he,he,restrict]
  split
  · rename_i h
    rw [ha h,inner_zero_left,inner_zero_left]
  rw [← fourier.inner_map_map b f,← fourier.inner_map_map b (fourier.symm _),
    fourier.apply_symm_apply,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs,OuterProjection.cut_ae (measurable R r M θ) (fourier f)] with ξ h h'
  rw [h']
  by_cases hx : r - (M+2)/R ≤ ⟪ξ,θ⟫
  · simp only [Set.indicator,Set.mem_setOf_eq,if_pos hx]
  · rw [h (lt_of_not_ge hx),inner_zero_left,inner_zero_left]

end
end SedenionicHopf.OuterTail
