import SedenionicHopf.CertWitness
import SedenionicHopf.CertDegree

/-!
# Lemma 20.21 and Corollary 20.21a, integral edition 4.17

Both estimates concern the same explicit exponent. The positive excess
measures this certificate. It does not establish equality in Theorem 20.1.
-/

namespace SedenionicHopf.Chapter20Certificate

open EuclideanWirtinger FourierPositive FourierTestMargin RationalCheck
  Filter Chapter20SharpRates
open scoped Real Polynomial FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

/-- The exact degrees and the exact fraction belong to one construction. -/
theorem polynomials :
    ∃ S T H : ℝ[X], RationalNodes.Conditions S T H ∧
      (RationalNodes.R * (S + T)).natDegree = 167 ∧
      (RationalNodes.R * (S - T)).natDegree = 167 ∧
      (S+T).eval 0 * RationalDigits.den =
        (4 * RationalNodes.B * H.eval 0) * RationalDigits.num := by
  obtain ⟨S,T,H,h,he⟩ := CertWitness.witness
  obtain ⟨hp,hq⟩ := CertDegree.degrees h
  exact ⟨S,T,H,h,hp,hq,he⟩

open RationalNodes RationalSign

/-- The common value used for normalization is strictly positive. -/
theorem common_value {S T H : ℝ[X]} (hc : Conditions S T H) :
    S.eval (A/B) = T.eval (A/B) ∧ 0 < S.eval (A/B) := by
  obtain ⟨hd,_,_,_,_,hg,hh,_,hcG,hcH⟩ := hc
  have hB : B ≠ 0 := by norm_num [B]
  have he : S.eval (A/B) = T.eval (A/B) := by
    apply sub_eq_zero.mp
    rw [← Polynomial.eval_sub,hd,Polynomial.eval_mul,linear,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      mul_div_cancel₀ _ hB,sub_self,zero_mul]
  have hp := (coefficient_signs (A/B) (S+T) H hg hh hcG hcH).1 0 le_rfl
  rw [add_zero,Polynomial.eval_add,← he] at hp
  exact ⟨he,by linarith only [hp]⟩

/-- Both degree statements, the scaled Fourier pair and the interval for its
origin ratio refer to a single choice of polynomials and Schwartz function. -/
theorem realization :
    ∃ (S T H : ℝ[X]) (f : SchwartzMap E ℂ), Conditions S T H ∧
      S.eval (A/B) = T.eval (A/B) ∧ 0 < S.eval (A/B) ∧
      (R * (S + T)).natDegree = 167 ∧ (R * (S - T)).natDegree = 167 ∧
      (∀ x, f x = primal (A/B) (P A B D.eval (S+T).eval) x) ∧
      (∀ ξ, 𝓕 f ξ = dual (A/B) (P A B D.eval (S+T).eval) (Q A B D.eval H.eval) ξ) ∧
      HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ f 0 = 1 ∧
      π * (f 0).re / (2 * (𝓕 f 0).re) = (S+T).eval 0 / (4 * B * H.eval 0) ∧
      (S+T).eval 0 / (4 * B * H.eval 0) = tau ∧
      let δ := π * (f 0).re / (2 * (𝓕 f 0).re) - π / √3
      61898611961983657065640 < 10^124 * δ ∧
        10^124 * δ < 61898611961983657065641 ∧ 0 < δ ∧ δ < 6.19 / 10^102 ∧
        δ < 1 / 10^100 := by
  obtain ⟨S,T,H,hc,hp,hq,he⟩ := polynomials
  obtain ⟨hm,hm'⟩ := common_value hc
  obtain ⟨f,hx,hξ,hf,h0,hr,hs,hrad,h1,hg⟩ := certificate_pair hc
  have hratio : π * (f 0).re / (2 * (𝓕 f 0).re) = (S+T).eval 0 / (4 * B * H.eval 0) := by
    rw [← hg,exponent,Nat.cast_one,div_one,Real.rpow_one]
    ring
  have ht := Chapter20Rational.ratio hc he
  refine ⟨S,T,H,f,hc,hm,hm',hp,hq,hx,hξ,hf,h0,hr,hs,hrad,Complex.ext h1 (hr 0),hratio,ht,?_⟩
  rw [hratio,ht]
  obtain ⟨hl,hu⟩ := RationalCheck.width
  simp only [RationalWidth.A,Nat.cast_ofNat] at hl hu
  exact ⟨hl,hu.trans_eq (by norm_num),tolerance⟩

/-- The radial test, with the origin quotient written as on page 295. -/
theorem test :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ f 0 = 1 ∧
      π * (f 0).re / (2 * (𝓕 f 0).re) = tau := by
  obtain ⟨_,_,_,f,_,_,_,_,_,_,_,hf,h0,hr,hs,hrad,h1,hg,ht,_⟩ := realization
  exact ⟨f,hf,h0,hr,hs,hrad,h1,hg.trans ht⟩

/-- The strict integer interval for the actual test and the improved tolerance. -/
theorem corollary_20_21a :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ f 0 = 1 ∧
      let δ := π * (f 0).re / (2 * (𝓕 f 0).re) - π / √3
      61898611961983657065640 < 10^124 * δ ∧
        10^124 * δ < 61898611961983657065641 ∧ 0 < δ ∧ δ < 6.19 / 10^102 := by
  obtain ⟨_,_,_,f,_,_,_,_,_,_,_,hf,h0,hr,hs,hrad,h1,_,_,hl,hu,hp,hb,_⟩ := realization
  exact ⟨f,hf,h0,hr,hs,hrad,h1,hl,hu,hp,hb⟩

/-- A rational planar Fourier certificate with excess strictly below 10⁻¹⁰⁰. -/
theorem lemma_20_21 :
    ∃ f : SchwartzMap E ℂ, HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ f 0 = 1 ∧
      let δ := π * (f 0).re / (2 * (𝓕 f 0).re) - π / √3
      0 < δ ∧ δ < 1 / 10^100 := by
  obtain ⟨f,hf,h0,hr,hs,hrad,h1,he⟩ := test
  refine ⟨f,hf,h0,hr,hs,hrad,h1,?_⟩
  rw [he]
  exact ⟨tolerance.1,tolerance.2.2⟩

/-- The unconditional planar rate interval immediately before Corollary 20.22. -/
theorem planar_interval :
    π / √3 ≤ liminf (rateSequence 1) atTop ∧
    liminf (rateSequence 1) atTop ≤ limsup (rateSequence 1) atTop ∧
    limsup (rateSequence 1) atTop < π / √3 + 6.19 / 10^102 :=
  Chapter20Rational.planar_interval CertWitness.witness

/-- The rational exponent also gives a lower bound for every normalized moment. -/
theorem moments {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c * ((d:ℝ) / Real.log d ^ MomentLaw.gamma p) * Real.exp (-tau * d) ≤
        MomentCost.error p d :=
  Chapter20Rational.moments CertWitness.witness hp

end
end SedenionicHopf.Chapter20Certificate
