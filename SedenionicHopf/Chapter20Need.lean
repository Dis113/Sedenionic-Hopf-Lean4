import SedenionicHopf.RestrictMoment
import SedenionicHopf.RestrictWindow
import SedenionicHopf.RestrictSum
import SedenionicHopf.Chapter20Band

/-!
# The annular sum in the planar restriction argument

The window correction is small compared with the initial shell mass.
The annular sum is therefore bounded below. A uniform cap and a global
energy estimate give the improved L¹ lower bound after summation.
-/

namespace SedenionicHopf.Chapter20Need

open Filter MeasureTheory EuclideanWirtinger GaussianWindowNorms WindowDecay
  RestrictEnergy RestrictBands Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {T S R l V κ c K H : ℝ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ}

/-- One term of the normalized sum, before the weight j+1. -/
def part (R l V : ℝ) (Φ : Source 1 → ℂ) (j : ℕ) : ℝ :=
  Real.exp (π*l*(R^2-j)) / (V*R^4) * ∫ η in thin R l j, ‖𝓕 Φ η‖^2

private theorem partition (hl : 1 ≤ l) (hr : 0 < R) (hv : 0 < V)
    (hi : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    RestrictPartition.moment R l Φ ≤ V * R^4 *
      ∑ i ∈ Finset.range (⌊R^2/2⌋₊ + 1), ((i:ℝ)+1) * part R l V Φ i := by
  refine (RestrictPartition.upper hl hi).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold part
  field_simp
  rw [mul_assoc]

/-- Equation `need33` for the same cutoff witness and lift as the first
moment theorem. Any radius in the indicated range can be used. -/
theorem need33 (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ} {T R : ℝ},
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      let V := S^2/2
      1 ≤ R → l ≤ 1.1 → Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum T S R G →
        c * V ≤ MeanShell.mass T S R G →
        c/4 ≤ ∑ i ∈ Finset.range (⌊R^2/2⌋₊ + 1), ((i:ℝ)+1) * part R l V Φ i := by
  filter_upwards [width_large hκ, RestrictWindow.small hκ (by positivity : 0 < c/4)]
    with Q hS hw
  intro d G Φ T R S l V hr hu hf he hm
  have hsp : 0 < S := zero_lt_one.trans_le hS
  have hv : 0 < V := by unfold V; positivity
  have hR := zero_lt_one.trans_le hr
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have ht := Chapter20Band.supported hR he
  have hi := ParsevalL1.integrable_fourier_norm_sq hf (integrability hf ht l).1
  have hp := partition hl hR hv hi
  have h := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ R^4)).trans
    (RestrictMoment.comparison hsp hR hu hf he)
  have herr := mul_le_mul_of_nonneg_left (hw R hr) (by positivity : 0 ≤ 2*R^4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V * R^4)
  change 2 * R^4 * RestrictPartition.moment R l (fun x : Source 1 => (W S x : ℂ)) ≤
    2 * R^4 * (c / 4 * V) at herr
  linarith only [h,herr,hp]

/-- A common local cap and a global energy bound imply the desired lower
bound on the physical first moment. The cutoff L is chosen just once. -/
theorem summed (hκ : 0 < κ) (hc : 0 < c) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ L b : ℝ, 20 ≤ L ∧ 0 < b ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source 1 → Source d} {Φ : Source 1 → ℂ} {T R : ℝ},
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      let V := S^2/2
      10 ≤ R → L ≤ R^2/4 → l ≤ 1.1 → Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum T S R G →
      c * V ≤ MeanShell.mass T S R G →
      (∀ i : ℕ, (i : ℝ) ≤ R^2/2 → ∀ y, energy R Φ (enlarged R l i) y ≤
        K * R^6 * Real.exp (-π*l*(R^2-i))) →
      weighted l Φ ≤ H * V * R^4 →
      b * R^((3:ℝ)/2) * Real.exp (-(π*l*R^2/2)) ≤ (∫ x, ‖Φ x‖)/V := by
  have hp := RestrictRetention.coefficient_pos
  obtain ⟨L,b,hL,hb,hs⟩ := RestrictSum.lower (by positivity : 0 < c/4)
    (by positivity : 0 ≤ 800 * Real.sqrt K / (1/2 - 1/(4*π)))
    (by positivity : 0 ≤ 32 * Real.exp (8*π) * H / (1/2 - 1/(4*π)))
  refine ⟨L,b,hL,hb,?_⟩
  filter_upwards [width_large hκ, need33 hκ hc] with Q hS hn
  intro d G Φ T R S l V hR hL' hu hf he hm hcap hw
  have hsp : 0 < S := zero_lt_one.trans_le hS
  have hv : 0 < V := by unfold V; positivity
  have hr : 0 < R := by linarith
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ (∫ x, ‖Φ x‖) / V := div_nonneg (integral_nonneg fun _ => norm_nonneg _) hv.le
  refine hs _ _ hr hl hN (hn (by linarith : 1 ≤ R) hu hf he hm) ?_
  intro i hi
  have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi' : (i : ℝ) ≤ R^2/2 :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  exact Chapter20Band.contribution hR hl (by linarith) (Nat.cast_nonneg i) hi' hL hL'
    hf (Chapter20Band.supported hr he) hv hK (hcap i hi') hw

end
end SedenionicHopf.Chapter20Need
