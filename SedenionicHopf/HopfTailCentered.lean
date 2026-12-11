import SedenionicHopf.HopfTail
import SedenionicHopf.HopfTailWitness
import SedenionicHopf.Chapter20SliceCaps

/-!
# The first packet bound of (hopfpack39) for the centered witness
-/

namespace SedenionicHopf.HopfTailCentered

open MeasureTheory Filter EuclideanWirtinger BargmannInput WindowDecay
  OuterProjectionFourier DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- A single constant works for every direction set and every band radius.
The second estimate is the energy part of (hopfpack39). -/
theorem packets (hn : 2 ≤ n) {B κ μ M : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hμ : 0 < μ) (hM : 0 ≤ M) (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ {d : ℕ} {G : Source n → Source d} {Φ : E → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      let l := 1 + (S^2)⁻¹
      let V := (S^2/2)^n
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∀ {ι : Type} {s : Finset ι} {θ : ι → E} {m : ι → E → ℝ} {r : ℝ},
      R/2 ≤ r → r ≤ 2*R →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, Measurable (m i)) →
      (∀ i ∈ s, ∀ ξ, 0 ≤ m i ξ) →
      (∀ i ∈ s, ∀ ξ, m i ξ ≤ 1) →
      (∀ i ∈ s, ∀ ξ, m i ξ ≠ 0 → |⟪ξ,θ i⟫ - r| ≤ M/R) →
      ∃ (f : L²) (a : ι → L²), Integrable f ∧
        (∫ x, ‖f x‖) = factor R r l * (∫ x, ‖Φ x‖) ∧
        (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
        (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) ∧
        (∑ i ∈ s, ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ K*V ∧
        (∑ i ∈ s, ∫ x, ‖a i x‖^2) ≤ K*V := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨H,hH,hmass⟩ := Chapter20SliceCaps.globalMass n hB hκ hμ C p
  obtain ⟨K,hK,hbound⟩ := HopfTail.outertail34 hn hM hH
  refine ⟨K,hK,?_⟩
  filter_upwards [hmass, width_large hκ, eventually_ge_atTop (0 : ℝ)] with Q hglobal hS hQ
  intro d G Φ S R l V hg hi hΦ ι s θ m r hr hr' hθ hsep hc hnonneg hb hs
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hR' := zero_lt_one.trans_le hR
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hV : 0 < V := by unfold V; positivity
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hl' : l ≤ 2 := by
    have h : (S^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS)
    unfold l
    linarith
  have hsupport := SliceGlobalSpectrum.supported hR' hΦ
  obtain ⟨f,hf,hN,hF,hE⟩ := HopfTailWitness.normalized hR' r l hi hsupport
  obtain ⟨a,ha⟩ := HopfTailWitness.project f hc hnonneg hb
  have ht := hbound (f := f) hR hr hr' hl hl' hV hθ hsep hi hsupport (hglobal hg hi hΦ) hE
  refine ⟨f,a,hf,hN,hF,ha,ht,(HopfTail.energy hR ?_ ?_ ha).trans ht⟩
  · intro i hi
    filter_upwards [ha i hi] with ξ hξ
    intro hx
    apply hs i hi ξ
    intro hz
    apply hx
    rw [hξ,hz,Complex.ofReal_zero,zero_mul]
  · intro i hi
    filter_upwards with ξ
    rw [abs_of_nonneg (hnonneg i hi ξ)]
    exact hb i hi ξ

end
end SedenionicHopf.HopfTailCentered
