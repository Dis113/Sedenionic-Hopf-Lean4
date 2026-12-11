import SedenionicHopf.Chapter20Hexagonal

/-!
# The second logarithmic term in Theorem 20.17

The lower estimate on the capacity gap is the only additional input.
The other side follows from the hexagonal construction of Proposition 20.7.
-/

namespace SedenionicHopf.DampSharp

open Filter ProjectiveCapacity
open scoped Real

noncomputable section

variable {c : ℝ}

/-- Keep the one-sided logarithmic losses and the two constants separate. -/
theorem sides (hc : 0 < c) (h : ∀ᶠ d : ℕ in atTop,
    let Q := (d : ℝ)
    c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-(π / √3)*Q) ≤ 1 - capacity 1 d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
      let err := -Real.log (1 - capacity 1 d) - (π / √3 * d - Real.log d)
      (-Real.log K) ≤ err ∧ err ≤ 3/2 * Real.log (Real.log d) - Real.log c := by
  obtain ⟨K,hK,hgap⟩ := Chapter20Hexagonal.planar_gap
  refine ⟨K,hK,?_⟩
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,hgap,ht.eventually (eventually_gt_atTop (1:ℝ))] with d hlo hhi hd
  have hd₀ : 0 < (d:ℝ) := zero_lt_one.trans hd
  have hl := Real.log_pos hd
  have hp : 0 < c * (d / Real.log d ^ ((3:ℝ)/2)) * Real.exp (-(π / √3)*d) := by
    positivity
  have hu := Real.log_le_log hp hlo
  have hv := Real.log_le_log (hp.trans_le hlo) hhi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),
    Real.log_div hd₀.ne' (by positivity),Real.log_rpow hl,Real.log_exp] at hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hK.ne' hd₀.ne',
    Real.log_exp] at hv
  exact ⟨by linarith only [hv],by linarith only [hu]⟩

/-- Equation (second34) with an explicit big-O inequality. -/
theorem second34 (hc : 0 < c) (h : ∀ᶠ d : ℕ in atTop,
    let Q := (d : ℝ)
    c * (Q / Real.log Q ^ ((3:ℝ)/2)) * Real.exp (-(π / √3)*Q) ≤ 1 - capacity 1 d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      |-Real.log (1 - capacity 1 d) - (π / √3 * d - Real.log d)| ≤
        C * Real.log (Real.log d) := by
  obtain ⟨K,_,hs⟩ := sides hc h
  refine ⟨2,by norm_num,?_⟩
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  filter_upwards [hs,hl.eventually (eventually_ge_atTop (Real.log K / 2)),
    hl.eventually (eventually_ge_atTop (-2 * Real.log c))] with d hd h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [hd.1,h₁],by linarith only [hd.2,h₂]⟩

end
end SedenionicHopf.DampSharp
