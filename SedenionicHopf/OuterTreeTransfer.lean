import SedenionicHopf.OuterTail
import SedenionicHopf.OuterTreeEnumeration

/-!
# Quadratic and tail budgets under sector restriction and padding

The tube convolution of the zero class vanishes at every point. Thus
the padded tube sum is pointwise dominated by the original positive
sum. The directional tail is charged only on active leaves.
-/

namespace SedenionicHopf.OuterTree

open MeasureTheory Filter Finset EuclideanWirtinger Packet OuterProjectionFourier
  OuterTests OuterBudget OuterTail
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {ι : Type} {s t : Finset ι} {e : ℕ → ι} {θ : ι → E} {a : ι → L²}
  {f : L²} {R r M W : ℝ}

theorem pad_energy (a : ι → L²) (ht : t ⊆ s) (he : Padded t e) :
    (∑ i ∈ range (2 ^ Nat.clog 2 t.card), ∫ x, ‖pad t.card e a i x‖ ^ 2) ≤
      ∑ j ∈ s, ∫ x, ‖a j x‖ ^ 2 := by
  rw [pad_sum_apply he a (fun _ b => ∫ x, ‖b x‖ ^ 2)]
  · exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
  · intro _ _
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
    simp [hx]

private theorem tube_zero (R : ℝ) (v x : E) : tubeEnergy R 0 v x = 0 := by
  unfold tubeEnergy PacketConvolution.conv
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with z hz
  simp [hz]

theorem pad_tube (hR : 1 ≤ R) (ht : t ⊆ s) (he : Padded t e)
    (hW : Bound volume (fun x => (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) W) :
    Bound volume (fun x => (∑ i ∈ range (2 ^ Nat.clog 2 t.card),
      tubeEnergy R (pad t.card e a i) (θ (e i)) x) ^ 2) W := by
  have heq (x : E) : (∑ i ∈ range (2 ^ Nat.clog 2 t.card),
      tubeEnergy R (pad t.card e a i) (θ (e i)) x) =
      ∑ j ∈ t, tubeEnergy R (a j) (θ j) x :=
    pad_sum_apply he a (fun j b => tubeEnergy R b (θ j) x) (fun j _ => tube_zero R (θ j) x)
  simp_rw [heq]
  have hle (x : E) : (∑ j ∈ t, tubeEnergy R (a j) (θ j) x) ^ 2 ≤
      (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => tube_nonneg hR _ _ _)
      (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => tube_nonneg hR _ _ _) _
  have hi : Integrable (fun x => (∑ j ∈ t, tubeEnergy R (a j) (θ j) x) ^ 2) := by
    refine hW.1.mono' ((Finset.measurable_sum t fun j _ =>
      tube_measurable hR (a j) (θ j)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x
  exact ⟨hi, fun _ => sq_nonneg _, (integral_mono hi hW.1 hle).trans hW.2.2⟩

theorem pad_tail (R r M : ℝ) (a : ι → L²) (f : L²) (θ : ι → E)
    (ht : t ⊆ s) (he : Padded t e) :
    (∑ i ∈ range (2 ^ Nat.clog 2 t.card), tail R r M f (pad t.card e a i) (θ (e i))) ≤
      ∑ j ∈ s, ∫ ξ in {ξ | r - (M + 2) / R ≤ ⟪ξ, θ j⟫}, ‖fourier f ξ‖ ^ 2 := by
  rw [pad_sum_apply he a (fun j b => tail R r M f b (θ j)) (fun _ _ => by simp [tail])]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ =>
    integral_nonneg fun _ => sq_nonneg _)
  refine sum_le_sum fun j _ => ?_
  unfold tail
  split
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact le_rfl

theorem sum_pairing (s : Finset ι) (a : ι → L²) (f : L²) :
    (∫ x, f x * conj (∑ i ∈ s, a i x)) = ∑ i ∈ s, (inner (a i) f : ℂ) := by
  simp_rw [map_sum, Finset.mul_sum, L2.inner_def]
  rw [← integral_finset_sum s (fun i _ => L2.integrable_inner (𝕜 := ℂ) (a i) f)]
  rfl

theorem pad_pairing (a : ι → L²) (f : L²) (he : Padded t e) :
    (∫ x, f x * conj (total (Nat.clog 2 t.card) (pad t.card e a) x)) =
      ∑ i ∈ range (2 ^ Nat.clog 2 t.card), pad t.card e (fun j => (inner (a j) f : ℂ)) i := by
  unfold total
  rw [sum_pairing, pad_sum he]
  exact pad_sum_apply he a (fun _ b => (inner b f : ℂ)) fun _ _ => inner_zero_left _

end

end SedenionicHopf.OuterTree
