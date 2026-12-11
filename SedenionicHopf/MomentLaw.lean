import SedenionicHopf.MomentInverse
import SedenionicHopf.MomentCost
import SedenionicHopf.MomentPower
import SedenionicHopf.Chapter20Damping
import SedenionicHopf.Chapter20CapacityBounds

/-!
# Logarithmic laws for the least planar dimension in Corollary 20.20

The lower rate depends on the moment exponent. The upper rate follows
from the same theta construction for every exponent, including infinity.
The resulting inverse estimate keeps the coefficient of the iterated
logarithm and gives a bounded remainder for all p ≥ 2.
-/

namespace SedenionicHopf.MomentLaw

open Filter
open scoped ENNReal Topology Real

noncomputable section

/-- The logarithmic loss vanishes from the quadratic endpoint onwards. -/
def gamma (p : ℝ≥0∞) : ℝ := if p ≤ 2 then MomentPower.loss p.toReal else 0

/-- Lower bound on the optimal normalized error at large dimensions. -/
def Rates (p : ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-(π / √3)*d) ≤ MomentCost.error p d

variable {p : ℝ≥0∞}

theorem gamma_nonneg (hp : 1 ≤ p) : 0 ≤ gamma p := by
  rw [gamma]
  split
  · rename_i hp'
    have h₂ := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp'
    have h₁ := ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) hp') hp
    rw [ENNReal.toReal_ofNat] at h₂
    rw [ENNReal.toReal_one] at h₁
    exact (MomentPower.bounds h₁ h₂).1
  · exact le_rfl

theorem gamma_zero (hp : 2 ≤ p) : gamma p = 0 := by
  rcases hp.eq_or_lt with rfl | h
  · rw [gamma, if_pos le_rfl, ENNReal.toReal_ofNat]
    exact MomentPower.endpoint.2.2.2
  · rw [gamma, if_neg (not_le.mpr h)]

theorem positive (hr : Rates p) : ∀ᶠ d : ℕ in atTop, 0 < MomentCost.error p d := by
  obtain ⟨c,hc,h⟩ := hr
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually (eventually_gt_atTop (1:ℝ))] with d hlo hd
  have hd₀ : 0 < (d:ℝ) := zero_lt_one.trans hd
  have hl := Real.log_pos hd
  exact lt_of_lt_of_le (by positivity) hlo

/-- The direct logarithmic estimate with the full loss coefficient. -/
theorem direct (hp : 1 ≤ p) (hr : Rates p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℕ in atTop,
      |-Real.log (MomentCost.error p d) - (π / √3 * d - Real.log d)| ≤
        A + gamma p * Real.log (Real.log d) := by
  obtain ⟨c,hc,hlo⟩ := hr
  obtain ⟨K,hK,hhi⟩ := MomentCost.upper
  refine ⟨1 + |Real.log c| + |Real.log K|, by positivity, ?_⟩
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlo,hhi,ht.eventually (eventually_gt_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with d h₁ h₂ hd hl'
  have hd₀ : 0 < (d:ℝ) := zero_lt_one.trans hd
  have hl := Real.log_pos hd
  have hloss : 0 ≤ gamma p * Real.log (Real.log d) :=
    mul_nonneg (gamma_nonneg hp) (Real.log_nonneg hl')
  have hpos : 0 < c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-(π / √3)*d) :=
    by positivity
  have hu := Real.log_le_log hpos h₁
  have hv := Real.log_le_log (hpos.trans_le h₁) (h₂ p)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),
    Real.log_div hd₀.ne' (by positivity),Real.log_rpow hl,Real.log_exp] at hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hK.ne' hd₀.ne',
    Real.log_exp] at hv
  rw [abs_le]
  constructor
  · linarith only [hv, hloss, le_abs_self (Real.log K), abs_nonneg (Real.log c)]
  · linarith only [hu, neg_le_abs (Real.log c), abs_nonneg (Real.log K)]

/-- The least dimension for the Lᵖ error, with coefficient γ(p)/(π/√3). -/
theorem inverse_affine (hp : 1 ≤ p) (hr : Rates p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ MomentCost.error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤
          C + gamma p / (π / √3) * Real.log (Real.log U) := by
  obtain ⟨A,hA,h⟩ := direct hp hr
  exact MomentInverse.inverse_affine (by positivity) hA.le (gamma_nonneg hp)
    (MomentCost.antitone p) (positive hr) h

/-- The inverse law with an O(log log U) remainder. -/
theorem inverse (hp : 1 ≤ p) (hr : Rates p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ MomentCost.error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C * Real.log (Real.log U) := by
  obtain ⟨C,hC,h⟩ := inverse_affine hp hr
  have hg := gamma_nonneg hp
  refine ⟨C + gamma p / (π / √3), by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp MomentInverseBase.accuracy)
  filter_upwards [h, ht.eventually (eventually_ge_atTop 1)] with ε hε hl
  intro U
  obtain ⟨d,hd,hb⟩ := hε
  refine ⟨d,hd,hb.trans ?_⟩
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hC.le hl) le_rfl

/-- The remainder is bounded for every p ≥ 2, including p = ∞. -/
theorem bounded (hp : 2 ≤ p) (hr : Rates p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ MomentCost.error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C := by
  simpa only [gamma_zero hp, zero_div, zero_mul, add_zero] using
    inverse_affine ((by norm_num : (1:ℝ≥0∞) ≤ 2).trans hp) hr

/-- Least dimension for a capacity gap at most ε under the sharp planar test. -/
theorem capacity (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ 1 - ProjectiveCapacity.capacity 1 k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C * Real.log (Real.log U) := by
  obtain ⟨A,hA,h⟩ := Chapter20Damping.second34 ht
  exact MomentInverse.inverse (s := fun d => 1 - ProjectiveCapacity.capacity 1 d)
    (by positivity) hA.le (fun _ _ hd => sub_le_sub_left (CapacityMonotone.capacity_mono 1 hd) _)
    (Eventually.of_forall fun d => sub_pos.mpr (Chapter20CapacityBounds.capacity_lt_one 1 d)) h

end
end SedenionicHopf.MomentLaw
