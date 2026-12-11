import SedenionicHopf.SliceBand
import SedenionicHopf.SliceNeed
import SedenionicHopf.RestrictSum

/-!
# Summing the sliced annuli

Absorb the exterior error with one fixed offset. Incorporating the
transverse factor in the mass variable preserves the planar summation
lemma, including its quantitative control of the exponential tails.
-/

namespace SedenionicHopf.SliceSum

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  WindowDecay SliceBands RestrictEnergy Chapter20Restriction
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- A common cap and global bound force this lower bound on the first
moment. The constants and threshold are uniform in the lift. -/
theorem summed (n : ℕ) [NeZero n] {κ c K H : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ L b : ℝ, 20 ≤ L ∧ 0 < b ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source n → Source d} {Φ : Source n → ℂ} {T R : ℝ},
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      let V := (S^2/2)^n
      20 ≤ R → L ≤ R^2/8 → l ≤ 1.1 → Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum T S R G →
      c * V ≤ MeanShell.mass T S R G →
      (∀ i : ℕ, (i : ℝ) ≤ R^2/2 → ∀ y, energy R Φ (enlarged R l i) y ≤
        K * R^(2*n+4) * Real.exp (-π*l*(R^2-i))) →
      weighted l Φ ≤ H * V * R^4 →
      b * R^((3:ℝ)/2) * Real.exp (-(π*l*R^2/2)) ≤
        (R^(2*n)/R^2) * ((∫ x, ‖Φ x‖)/V) := by
  obtain ⟨F,hF,hres⟩ := Chapter20SliceRestriction.restriction n
  have hp := GaussianCapture.mass_pos n
  obtain ⟨L,b,hL,hb,hs⟩ := RestrictSum.lower (by positivity : 0 < c/4)
    (by positivity : 0 ≤ Real.sqrt (F*K) / GaussianCapture.mass n)
    (by positivity : 0 ≤ 32 * F * Real.exp (8*π) * H / GaussianCapture.mass n)
  refine ⟨L,b,hL,hb,?_⟩
  filter_upwards [width_large hκ, SliceNeed.need33 n hκ hc] with Q hS hn
  intro d G Φ T R S l V hR hL' hu hf he hm hcap hw
  have hsp : 0 < S := zero_lt_one.trans_le hS
  have hv : 0 < V := by unfold V; positivity
  have hr : 0 < R := by linarith
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ (∫ x, ‖Φ x‖) / V := div_nonneg (integral_nonneg fun _ => norm_nonneg _) hv.le
  refine hs _ _ hr hl (mul_nonneg (by positivity) hN) (hn (by linarith : 1 ≤ R) hu hf he hm) ?_
  intro i hi
  have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi' : (i : ℝ) ≤ R^2/2 :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  exact SliceBand.contribution hF hres hR hl (by linarith) (Nat.cast_nonneg i) hi' hL hL'
    hf (SliceGlobalSpectrum.supported hr he) hv hK (hcap i hi') hw

end
end SedenionicHopf.SliceSum
