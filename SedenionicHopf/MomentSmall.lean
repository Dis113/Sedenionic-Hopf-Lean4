import SedenionicHopf.Chapter20DampedTest

/-!
# Directional testing for the small moments in Corollary 20.20

Balance the two terms of Lemma 20.18 before summing over annuli.
The constant is independent of the moment exponent. At p = 4/3
the direct pairing gives a better logarithmic power.
-/

namespace SedenionicHopf.MomentSmall

open MeasureTheory Filter EuclideanWirtinger OuterTail OuterProjectionFourier
  Chapter20Directional Packet
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The choice of threshold also works when the normalized moment vanishes. -/
theorem threshold {L ε p : ℝ} (hL : 0 < L) (he : 0 ≤ ε) (hp : 0 < p) (hp' : p < 4) :
    ∃ A : ℝ, 0 < A ∧
      L * A * (ε/A)^(p/2) + (L * (ε/A)^p)^(1/4:ℝ) =
        2 * (L^((2+p)/(2*(4-p))) * ε^(p/(4-p))) := by
  have hd : 0 < 4-p := sub_pos.mpr hp'
  rcases he.eq_or_lt with h | h
  · subst ε
    refine ⟨1, one_pos, ?_⟩
    simp (disch := positivity) [Real.zero_rpow]
  let A := L^(-3/(4-p)) * ε^(-p/(4-p))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  rw [two_mul]
  apply congrArg₂ (· + ·)
  all_goals
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) ?_
    unfold A
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
    field_simp
    ring

/-- The nonnegative cap cover transfers the estimate to the actual Fourier energy. -/
theorem annular {c δ M D : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r V p : ℝ},
      1 ≤ R → δ * R ≤ r → r ≤ 2 * R → 0 < V → 1 ≤ p → p ≤ 4/3 →
      ∀ (s : Finset ι) (θ : ι → E) (a : ι → L²) (f : L²) (m : ι → E → ℝ) (S : Set E),
      MeasurableSet S → Integrable (fun x => ‖f x‖ ^ p) →
      (∀ i ∈ s, ∀ᵐ ξ, 0 ≤ m i ξ) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) →
      (∀ᵐ ξ, ξ ∈ S → 1 ≤ ∑ i ∈ s, m i ξ) →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ D * V →
      Integrable (fun x => (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) →
      (∫ x, (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) ≤ D * V * Real.log (2*R) →
      (∑ i ∈ s, ∫ ξ in {ξ | r - (M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D * V →
      (∫ ξ in S, ‖fourier f ξ‖^2) / V ≤
        C * Real.log (2*R)^((2+p)/(2*(4-p))) * (eta V p f)^(p/(4-p)) := by
  obtain ⟨K,hK,h⟩ := lemma_20_18 hc hδ hM hD
  refine ⟨K*2,by positivity,?_⟩
  intro ι R r V p hR hr hr' hV hp hp' s θ a f m S hs hf h0 hm hcover hθ hsep ha hu hi hw hd
  have hl : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have hn : 0 ≤ eta V p f :=
    mul_nonneg (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg (integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _)
  obtain ⟨A,hA,heq⟩ := threshold hl hn (zero_lt_one.trans_le hp) (by linarith)
  have ht := h hR hr hr' hV hp (by linarith) s θ a f hθ hsep ha hu hi hw hf hd A hA
  simp only [heq] at ht
  exact (div_le_div_of_nonneg_right (Chapter20DampedTest.cover hs h0 hm hcover) hV.le).trans
    (ht.trans_eq (by ring))

end
end SedenionicHopf.MomentSmall
