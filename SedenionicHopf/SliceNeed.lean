import SedenionicHopf.SliceMoment
import SedenionicHopf.SliceWindow
import SedenionicHopf.SliceGlobalSpectrum

/-!
# The annular sum in arbitrary dimension

The window correction is small compared with the initial shell mass.
The annular sum is therefore bounded below.
-/

namespace SedenionicHopf.SliceNeed

open Filter MeasureTheory EuclideanWirtinger GaussianWindowNorms WindowDecay
  SliceBands
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S R l V κ c : ℝ} {G : Source n → Source d} {Φ : Source n → ℂ}

/-- One term of the normalized sum, before the weight j+1. -/
def part (R l V : ℝ) (Φ : Source n → ℂ) (j : ℕ) : ℝ :=
  Real.exp (π*l*(R^2-j)) / (V*R^4) * ∫ η in thin R l j, ‖𝓕 Φ η‖^2

private theorem partition (hl : 1 ≤ l) (hr : 0 < R) (hv : 0 < V)
    (hi : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    SlicePartition.moment R l Φ ≤ V * R^4 *
      ∑ i ∈ Finset.range (⌊R^2/2⌋₊ + 1), ((i:ℝ)+1) * part R l V Φ i := by
  refine (SlicePartition.upper hl hi).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold part
  field_simp
  rw [mul_assoc]

/-- Equation `need33` for the same cutoff witness and lift as the first
moment theorem. Any radius in the indicated range can be used. -/
theorem need33 (n : ℕ) (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ} {T R : ℝ},
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      let V := (S^2/2)^n
      1 ≤ R → l ≤ 1.1 → Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum T S R G →
        c * V ≤ MeanShell.mass T S R G →
        c/4 ≤ ∑ i ∈ Finset.range (⌊R^2/2⌋₊ + 1), ((i:ℝ)+1) * part R l V Φ i := by
  filter_upwards [width_large hκ, SliceWindow.small n hκ (by positivity : 0 < c/4)]
    with Q hS hw
  intro d G Φ T R S l V hr hu hf he hm
  have hsp : 0 < S := zero_lt_one.trans_le hS
  have hv : 0 < V := by unfold V; positivity
  have hR := zero_lt_one.trans_le hr
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have ht := SliceGlobalSpectrum.supported hR he
  have hi := ParsevalL1.integrable_fourier_norm_sq hf (integrability hf ht l).1
  have hp := partition hl hR hv hi
  have h := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ R^4)).trans
    (SliceMoment.comparison hsp hR hu hf he)
  have herr := mul_le_mul_of_nonneg_left (hw R hr) (by positivity : 0 ≤ 2*R^4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V * R^4)
  change 2 * R^4 * SlicePartition.moment R l (fun x : Source n => (W S x : ℂ)) ≤
    2 * R^4 * (c / 4 * V) at herr
  linarith only [h,herr,hp]

end
end SedenionicHopf.SliceNeed
