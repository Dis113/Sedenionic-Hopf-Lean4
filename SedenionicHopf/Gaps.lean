import SedenionicHopf.Core

/-!
# The closing-gap formulas of Theorem 7.5

This module proves the scalar part of (7.11)–(7.12), including the exact
one-sided normalized limits. It does NOT prove that these expressions are
least positive eigenvalues of the full 16-dimensional witnesses. At r=1 the
closing eigenvalue is zero and the actual least positive gap jumps; the
one-sided limit concerns the noncollinear stratum only.
-/

namespace SedenionicHopf
open Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 0

def criticalPairGap (r : ℝ) : ℝ := 2 - (3*r + Real.sqrt (4-3*r^2))/2

def criticalTripleGap (r : ℝ) : ℝ := 3*(1-r)

def pairCoeff (r : ℝ) : ℝ :=
  6 / ((1+r)^2 * (4-3*r+Real.sqrt (4-3*r^2)))

def tripleCoeff (r : ℝ) : ℝ := 3/(1+r)

theorem pair_gap_factor (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    criticalPairGap r = (1-r^2)^2 * pairCoeff r := by
  have hrad : 0 ≤ 4-3*r^2 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hs := Real.sq_sqrt hrad
  have hden : 0 < 4-3*r+Real.sqrt (4-3*r^2) := by
    linarith [Real.sqrt_nonneg (4-3*r^2)]
  have hplus : 0 < 1+r := by linarith
  have hrat : criticalPairGap r * (4-3*r+Real.sqrt (4-3*r^2)) = 6*(1-r)^2 := by
    unfold criticalPairGap
    linear_combination -(1/2 : ℝ) * hs
  calc
    criticalPairGap r = 6*(1-r)^2 / (4-3*r+Real.sqrt (4-3*r^2)) :=
      (eq_div_iff (ne_of_gt hden)).2 hrat
    _ = (1-r^2)^2 * pairCoeff r := by
      unfold pairCoeff
      field_simp [ne_of_gt hden, ne_of_gt hplus] <;> ring

theorem triple_gap_factor (r : ℝ) (hr0 : 0 ≤ r) :
    criticalTripleGap r = (1-r^2) * tripleCoeff r := by
  have hplus : 0 < 1+r := by linarith
  unfold criticalTripleGap tripleCoeff
  field_simp [ne_of_gt hplus] <;> ring

def axisPairGap (ζ : ℝ) : ℝ := criticalPairGap (Real.sqrt (1-ζ^2))

def axisTripleGap (ζ : ℝ) : ℝ := criticalTripleGap (Real.sqrt (1-ζ^2))

def axisPairCoeff (ζ : ℝ) : ℝ := pairCoeff (Real.sqrt (1-ζ^2))

def axisTripleCoeff (ζ : ℝ) : ℝ := tripleCoeff (Real.sqrt (1-ζ^2))

theorem axis_pair_factor (ζ : ℝ) (h : ζ^2 ≤ 1) :
    axisPairGap ζ = ζ^4 * axisPairCoeff ζ := by
  have h0 := Real.sqrt_nonneg (1-ζ^2)
  have h1 : Real.sqrt (1-ζ^2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ζ]
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  unfold axisPairGap axisPairCoeff
  rw [pair_gap_factor _ h0 h1, hs]
  ring

theorem axis_triple_factor (ζ : ℝ) (h : ζ^2 ≤ 1) :
    axisTripleGap ζ = ζ^2 * axisTripleCoeff ζ := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  unfold axisTripleGap axisTripleCoeff
  rw [triple_gap_factor _ (Real.sqrt_nonneg _), hs]
  ring

theorem axis_pair_coeff_zero : axisPairCoeff 0 = 3/4 := by
  norm_num [axisPairCoeff, pairCoeff]

theorem axis_triple_coeff_zero : axisTripleCoeff 0 = 3/2 := by
  norm_num [axisTripleCoeff, tripleCoeff]

theorem axis_pair_coeff_continuous : ContinuousAt axisPairCoeff 0 := by
  unfold axisPairCoeff pairCoeff
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · norm_num

theorem axis_triple_coeff_continuous : ContinuousAt axisTripleCoeff 0 := by
  unfold axisTripleCoeff tripleCoeff
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · norm_num

/-- The normalized pair-gap limit is 3/4, i.e. quartic closing. -/
theorem pair_gap_limit :
    Tendsto (fun ζ : ℝ => axisPairGap ζ / ζ^4) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (3/4 : ℝ)) := by
  have hc : Tendsto axisPairCoeff (𝓝 (0 : ℝ)) (𝓝 (axisPairCoeff 0)) :=
    axis_pair_coeff_continuous
  rw [axis_pair_coeff_zero] at hc
  have ht := hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ ζ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ζ := self_mem_nhdsWithin
  have hl : ∀ᶠ ζ in 𝓝[Set.Ioi (0 : ℝ)] 0, ζ < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ ζ : ℝ in 𝓝 (0 : ℝ), ζ < 1 from Iio_mem_nhds (by norm_num))
  apply ht.congr'
  filter_upwards [hp, hl] with ζ hpos hlt
  have hζ : ζ^2 ≤ 1 := by
    nlinarith [mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr (le_of_lt hlt))]
  rw [axis_pair_factor ζ hζ]
  field_simp [ne_of_gt hpos] <;> ring

/-- The normalized triple-gap limit is 3/2, i.e. quadratic closing. -/
theorem triple_gap_limit :
    Tendsto (fun ζ : ℝ => axisTripleGap ζ / ζ^2) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (3/2 : ℝ)) := by
  have hc : Tendsto axisTripleCoeff (𝓝 (0 : ℝ)) (𝓝 (axisTripleCoeff 0)) :=
    axis_triple_coeff_continuous
  rw [axis_triple_coeff_zero] at hc
  have ht := hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ ζ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ζ := self_mem_nhdsWithin
  have hl : ∀ᶠ ζ in 𝓝[Set.Ioi (0 : ℝ)] 0, ζ < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ ζ : ℝ in 𝓝 (0 : ℝ), ζ < 1 from Iio_mem_nhds (by norm_num))
  apply ht.congr'
  filter_upwards [hp, hl] with ζ hpos hlt
  have hζ : ζ^2 ≤ 1 := by
    nlinarith [mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr (le_of_lt hlt))]
  rw [axis_triple_factor ζ hζ]
  field_simp [ne_of_gt hpos] <;> ring

end
end SedenionicHopf
