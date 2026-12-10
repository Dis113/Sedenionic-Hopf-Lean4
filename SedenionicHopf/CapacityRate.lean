import SedenionicHopf.ProjectiveCapacity
import SedenionicHopf.ExponentialAbsorption

/-!
# Limiting upper rate of the projective capacity gap

The finite-dimensional estimate gives eventual bounds on both sides
for the normalized logarithmic gap. Its upper limit is therefore taken
over a nonempty, bounded-below set of eventual upper bounds. Dividing out
the dimension scale sends the square-root error term to zero.
-/

namespace SedenionicHopf.CapacityRate

open Filter ProjectiveCapacity ExponentialAbsorption
open scoped Topology

noncomputable section

/-- Upper exponential rate in the target-dimension scale Q = d^(1/n). -/
def rate (n : ℕ) : ℝ :=
  Filter.limsup (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) Filter.atTop

private theorem correction_limit (M : ℝ) :
    Tendsto (fun Q : ℝ => M * Real.sqrt (Q * Real.log Q) / Q) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Q : ℝ => Real.log Q / Q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs : Tendsto (fun Q : ℝ => M * Real.sqrt (Real.log Q / Q)) atTop (𝓝 0) := by
    simpa using hlog.sqrt.const_mul M
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
  have he : Real.log Q / Q = (Q * Real.log Q) / Q ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_div' _ (sq_nonneg Q), Real.sqrt_sq hQ.le, mul_div_assoc]

variable (n : ℕ) [NeZero n] {B M : ℝ}
  (he : ∀ᶠ d : ℕ in Filter.atTop, let Q := dimensionScale n d
    0 < 1 - capacity n d ∧
      -Real.log (1 - capacity n d) ≤ B * Q + M * Real.sqrt (Q * Real.log Q))

include he

/-- The gap is positive and the normalized logarithm belongs to [0,B+ε]
for every sufficiently large target dimension. -/
theorem eventually_rate_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, 0 < 1 - capacity n d ∧
      -Real.log (1 - capacity n d) / dimensionScale n d ∈ Set.Icc 0 (B + ε) := by
  have hQlim := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsmall := ((correction_limit M).comp hQlim).eventually (gt_mem_nhds hε)
  filter_upwards [he, eventually_gt_atTop (0 : ℕ), hsmall] with d hd hdpos hm
  have hQ := dimensionScale_pos n hdpos
  have hnonneg := Real.log_nonpos hd.1.le (sub_le_self 1 (capacity_nonneg n d))
  refine ⟨hd.1, div_nonneg (neg_nonneg.mpr hnonneg) hQ.le, ?_⟩
  refine (div_le_div_of_nonneg_right hd.2 hQ.le).trans ?_
  rw [add_div, mul_div_cancel_right₀ _ hQ.ne']
  exact add_le_add_left (le_of_lt hm) _

/-- The finite-dimensional estimate guarantees a genuine real upper limit. -/
theorem rate_nonneg : 0 ≤ rate n := by
  have h := eventually_rate_bounds n he zero_lt_one
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (h.mono fun _ h' => h'.2.2))
  intro b hb
  obtain ⟨d, hd, hdb⟩ := (h.and hb).exists
  exact hd.2.1.trans hdb

/-- The sublinear error does not contribute to the limiting upper rate. -/
theorem rate_le : rate n ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := eventually_rate_bounds n he hε
  apply limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (h.mono fun _ h' => h'.2.1))
  exact h.mono fun _ h' => h'.2.2

end
end SedenionicHopf.CapacityRate
