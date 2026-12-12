import SedenionicHopf.RationalNodes
import SedenionicHopf.RationalCheck
import SedenionicHopf.Chapter20Moments

/-!
# Analytic and arithmetic reductions of 20.21 and 20.21a, version 4.17

The exact rational width is proved unconditionally for the stored integers.
This file states the analytic consequences for any finite polynomial witness.
CertWitness.witness supplies the data and Chapter20Certificate applies the results.
-/

namespace SedenionicHopf.Chapter20Rational

open EuclideanWirtinger FourierPositive FourierTestMargin RationalCheck
  Filter Chapter20SharpRates
open scoped Real Polynomial FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

/-- Finite polynomial data. The cross product ties the polynomial values to
the concrete integers whose width is checked by the Lean kernel. -/
def Witness : Prop :=
  ∃ S T H : ℝ[X], RationalNodes.Conditions S T H ∧
    (S+T).eval 0 * RationalDigits.den =
      (4 * RationalNodes.B * H.eval 0) * RationalDigits.num

/-- Recover the exact ratio from the witness, with a positive denominator. -/
theorem ratio {S T H : ℝ[X]} (hc : RationalNodes.Conditions S T H)
    (he : (S+T).eval 0 * RationalDigits.den =
      (4 * RationalNodes.B * H.eval 0) * RationalDigits.num) :
    (S+T).eval 0 / (4 * RationalNodes.B * H.eval 0) = tau := by
  obtain ⟨_,_,_,_,_,_,hh,_,_,hpos⟩ := hc
  have hH := RationalSign.polynomial_pos hh hpos (le_refl (0:ℝ))
  have hb : 0 < RationalNodes.B := by norm_num [RationalNodes.B]
  have hd : 0 < RationalDigits.den := by decide +kernel
  rw [tau,div_eq_div_iff (by positivity) (Nat.cast_ne_zero.mpr hd.ne'),mul_comm (RationalDigits.num:ℝ)]
  exact he

/-- The constructed test is radial and normalized. -/
theorem test (h : Witness) :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ (f 0).re = 1 ∧ exponent f = tau := by
  obtain ⟨S,T,H,hc,he⟩ := h
  obtain ⟨f,hf,h0,hr,hs,hrad,h1,hq⟩ := RationalNodes.certificate hc
  exact ⟨f,hf,h0,hr,hs,hrad,h1,hq.trans (ratio hc he)⟩

/-- The integer interval and both tolerances for the same test. -/
theorem width_of_witness (h : Witness) :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ (f 0).re = 1 ∧
      let δ := exponent f - π/√3
      (RationalWidth.A:ℝ) < 10^124 * δ ∧ 10^124 * δ < (RationalWidth.A:ℝ)+1 ∧
        0 < δ ∧ δ < 6.19 / 10^102 ∧ δ < 1 / 10^100 := by
  obtain ⟨f,hf,h0,hr,hs,hrad,h1,hq⟩ := test h
  refine ⟨f,hf,h0,hr,hs,hrad,h1,?_⟩
  rw [hq]
  exact ⟨width.1,width.2,tolerance⟩

/-- The interval for the planar rate on page 296 only requires the finite
data, independently of the sharp Fourier hypothesis of 20.1. -/
theorem planar_interval (h : Witness) :
    π / √3 ≤ liminf (rateSequence 1) atTop ∧
    liminf (rateSequence 1) atTop ≤ limsup (rateSequence 1) atTop ∧
    limsup (rateSequence 1) atTop < π / √3 + 6.19 / 10^102 := by
  obtain ⟨f,hf,h0,hr,hs,_,_,hq⟩ := test h
  have hl := (Chapter20FourierTransfer.rate_le_exponent hf h0 hr hs).2.trans_eq hq
  have he := CapacityRate.eventually_rate_bounds 1
    (Chapter20FourierTransfer.elementary_capacity_bound 1) zero_lt_one
  refine ⟨lower_limits.1,?_,hl.trans_lt ?_⟩
  · exact liminf_le_limsup
      (isBoundedUnder_of_eventually_le (he.mono fun _ hd => hd.2.2))
      (isBoundedUnder_of_eventually_ge (he.mono fun _ hd => hd.2.1))
  · linarith only [tolerance.2.1]

/-- The same finite data apply to every error moment in 20.20.
The exponent is τ here and has a strictly positive excess over π/√3. -/
theorem moments (h : Witness) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ MomentLaw.gamma p) * Real.exp (-tau * d) ≤
        MomentCost.error p d := by
  obtain ⟨f,hf,h0,hr,hs,_,_,hq⟩ := test h
  rw [← hq]
  exact MomentLower.lower hp hf h0 hr hs

end
end SedenionicHopf.Chapter20Rational
