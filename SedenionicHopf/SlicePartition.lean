import SedenionicHopf.SliceBands

/-!
# Discrete upper bound for the first spectral moment

Assign each frequency in the closed shell to the half-open unit band
indexed by the floor of its squared radial deficit. Including the last
index accounts for the inner boundary of the shell.
-/

namespace SedenionicHopf.SlicePartition

open MeasureTheory EuclideanWirtinger SliceBands
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

/-- The first moment of the squared radial deficit on the shell. -/
def moment (R l : ℝ) (Φ : Source n → ℂ) : ℝ :=
  ∫ ξ in {ξ : Source n | R^2/2 ≤ ‖ξ‖^2 / l^2 ∧ ‖ξ‖^2/l^2 ≤ R^2},
    (R^2 - ‖ξ‖^2/l^2) * Real.exp (π * ‖ξ‖^2/l) * ‖𝓕 Φ ξ‖^2

private theorem choose_band {R l : ℝ} (hl : 1 ≤ l) {ξ : Source n}
    (h₁ : R^2 / 2 ≤ ‖ξ‖^2 / l^2) (h₂ : ‖ξ‖^2 / l^2 ≤ R^2) :
    ∃ i ∈ Finset.range (⌊R^2/2⌋₊ + 1), ξ ∈ thin R l i ∧
      (R^2 - ‖ξ‖^2/l^2) * Real.exp (π * ‖ξ‖^2/l) ≤
        ((i : ℝ)+1) * Real.exp (π*l*(R^2-i)) := by
  let u := R^2 - ‖ξ‖^2/l^2
  have hu : 0 ≤ u := sub_nonneg.mpr h₂
  have hu' : u ≤ R^2 / 2 := by unfold u; linarith only [h₁]
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hlo := Nat.floor_le hu
  have hhi := Nat.lt_floor_add_one u
  refine ⟨⌊u⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hu')),
    ⟨hlo, hhi⟩, mul_le_mul hhi.le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (by positivity)⟩
  calc
    π * ‖ξ‖^2/l = π * l * (R^2 - u) := by unfold u; field_simp; ring
    _ ≤ π * l * (R^2 - ⌊u⌋₊) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hlo _) (by positivity)

/-- Upper estimate for the shell moment by finitely many unit-band energies.
Only the squared spectrum is required to be integrable. -/
theorem upper {R l : ℝ} {Φ : Source n → ℂ} (hl : 1 ≤ l)
    (hi : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    moment R l Φ ≤ ∑ i ∈ Finset.range (⌊R^2/2⌋₊ + 1),
      ((i : ℝ)+1) * Real.exp (π*l*(R^2-i)) * (∫ η in thin R l i, ‖𝓕 Φ η‖^2) := by
  let S := {ξ : Source n | R^2/2 ≤ ‖ξ‖^2/l^2 ∧ ‖ξ‖^2/l^2 ≤ R^2}
  let I := Finset.range (⌊R^2/2⌋₊ + 1)
  let c (i : ℕ) := ((i : ℝ)+1) * Real.exp (π*l*(R^2-i))
  let F (i : ℕ) := (thin (n := n) R l i).indicator (fun ξ => c i * ‖𝓕 Φ ξ‖^2)
  have hm : Measurable (fun ξ : Source n => ‖ξ‖^2/l^2) := by fun_prop
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hF (i : ℕ) : Integrable (F i) :=
    (hi.const_mul (c i)).indicator (measurableSet_thin R l i)
  have hpos (i : ℕ) (ξ : Source n) : 0 ≤ F i ξ := by
    unfold F
    apply Set.indicator_nonneg
    intro x _
    unfold c
    positivity
  have hsum : Integrable (fun ξ => ∑ i ∈ I, F i ξ) :=
    integrable_finset_sum I (fun i _ => hF i)
  calc
    moment R l Φ ≤ ∫ ξ in S, ∑ i ∈ I, F i ξ := by
      apply integral_mono_of_nonneg _ hsum.integrableOn
      · filter_upwards [ae_restrict_mem hs] with ξ hξ
        obtain ⟨i, hI, hb, hle⟩ := choose_band (ξ := ξ) hl hξ.1 hξ.2
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => hpos j ξ) hI)
        unfold F
        rw [Set.indicator_of_mem hb]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · filter_upwards [ae_restrict_mem hs] with ξ hξ
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2) (Real.exp_pos _).le) (sq_nonneg _)
    _ ≤ ∫ ξ, ∑ i ∈ I, F i ξ := setIntegral_le_integral hsum
        (Filter.Eventually.of_forall fun ξ => Finset.sum_nonneg fun i _ => hpos i ξ)
    _ = _ := by
      rw [integral_finset_sum I (fun i _ => hF i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold F
      rw [integral_indicator (measurableSet_thin R l i), integral_const_mul]

end
end SedenionicHopf.SlicePartition
