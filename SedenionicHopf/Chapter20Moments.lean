import SedenionicHopf.MomentLower

/-!
# Corollary 20.20 of the integral edition, version 4.17

The exponent in (20.45) bounds the possible loss. The only external
assumption is the sharp planar Fourier test of Theorem 20.1. In particular
no radiality or contractivity is imposed on the moment argument.
-/

namespace SedenionicHopf.Chapter20Moments

open Filter MomentLaw MomentCost FourierTestMargin ProjectiveCapacity
open scoped ENNReal Topology Real

noncomputable section

variable {p : ℝ≥0∞}

/-- Values of the actual loss function at the four distinguished moments. -/
theorem endpoints :
    gamma 1 = 3/2 ∧ gamma (4/3) = 1/4 ∧ gamma 2 = 0 ∧ gamma ⊤ = 0 := by
  refine ⟨?_,?_,gamma_zero le_rfl,gamma_zero le_top⟩
  · rw [gamma,if_pos (by norm_num),ENNReal.toReal_one]
    exact MomentPower.endpoint.2.2.1
  · have h : (4:ℝ≥0∞)/3 ≤ 2 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
    rw [gamma,if_pos h,ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat]
    exact MomentPower.endpoint.1

theorem rates (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) (hp : 1 ≤ p) : Rates p := by
  obtain ⟨a,ha,h0,har,hsign,he⟩ := ht
  have hb : exponent a = π / √3 := by
    rw [exponent, he, mul_div_cancel_right₀ _ h0.ne']
    norm_num
    ring
  unfold Rates
  simpa only [hb] using MomentLower.lower hp ha h0 har hsign

/-- Equation (20.45). The upper constant and its threshold work for all moments. -/
theorem bounds (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-(π / √3)*d) ≤ error p d ∧
      error p d ≤ C * d * Real.exp (-(π / √3)*d) := by
  obtain ⟨C,hC,hu⟩ := MomentCost.upper
  refine ⟨C,hC,fun p hp => ?_⟩
  obtain ⟨c,hc,hl⟩ := rates ht hp
  exact ⟨c,hc,(hl.and hu).mono fun _ h => ⟨h.1,h.2 p⟩⟩

/-- An explicit upper bound on the coefficient in the inverse-law remainder. -/
theorem inverse_affine (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤
          C + gamma p / (π / √3) * Real.log (Real.log U) :=
  MomentLaw.inverse_affine hp (rates ht hp)

/-- All three conclusions, including both least-dimension problems.
The bounded remainder is asserted for the error with p ≥ 2 only. -/
theorem corollary_20_20 (ht : Chapter20SharpRates.Test 1 1 (2 / √3)) :
    (∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ gamma p) * Real.exp (-(π / √3)*d) ≤ error p d ∧
      error p d ≤ C * d * Real.exp (-(π / √3)*d)) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C * Real.log (Real.log U)) ∧
    (∀ p : ℝ≥0∞, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ error p k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let U := Real.log (1/ε)
      ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ 1 - capacity 1 k ≤ ε} d ∧
        |(d : ℝ) - (U + Real.log U) / (π / √3)| ≤ C * Real.log (Real.log U)) :=
  ⟨bounds ht,fun _ hp => MomentLaw.inverse hp (rates ht hp),
    fun _ hp => MomentLaw.bounded hp (rates ht (le_trans (by norm_num) hp)),MomentLaw.capacity ht⟩

end
end SedenionicHopf.Chapter20Moments
