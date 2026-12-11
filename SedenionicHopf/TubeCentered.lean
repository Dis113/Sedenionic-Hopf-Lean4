import SedenionicHopf.TubePackets
import SedenionicHopf.TubeStability
import SedenionicHopf.TubeEndMain
import SedenionicHopf.Chapter20HopfDirections

/-!
# The averaged square estimate for the centered packets
-/

namespace SedenionicHopf.TubeCentered

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Tube HopfCapChart OuterProjectionFourier TubePlateau TubeStability Chapter20HopfDirections
open scoped Real FourierTransform RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The packets may be any L² representatives with the prescribed spectra.
In particular this applies to the very same family as the outward tail bound. -/
theorem square (hn : 2 ≤ n) {P A K : ℝ} (hP : 0 < P) (hA : 0 < A) (hK : 0 < K) :
    ∃ U : ℝ, 0 < U ∧ ∀ {ι : Type} {s : Finset ι} {θ : ι → E} {m : ι → E → ℝ}
      {T S R j H ε : ℝ} {d : ℕ} {G : E → Source d} {Φ : E → ℂ} {f : L²} {a : ι → L²},
      let l := 1+(S^2)⁻¹
      let r := l*Real.sqrt (R^2-j)
      100*(24+1) ≤ R → 10 ≤ S → 2*(n:ℝ) ≤ S → R ≤ S → 0 ≤ j → j ≤ R^2/2 →
      Good T ε G → ε ≤ 1 → Chapter20Patch.Bounds T S R 5 P G →
      (s.card : ℝ) ≤ K * R^(2*n-1) →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1/R ≤ ‖θ i - θ k‖) →
      Covered (order n) R l j A H s θ m →
      𝓕 Φ = MeanRemainder.spectrum T S R G →
      (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) →
      Integrable (fun x => (∑ i ∈ s, average R (a i) (θ i) x)^2) ∧
      (∫ x, (∑ i ∈ s, average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * (S^2/2)^n := by
  obtain ⟨C,hC,hmain⟩ := TubeEndMain.bound hn hP.le (by norm_num : (0:ℝ) ≤ 24) hA.le
  have hm := TubeMass.mass_nonneg n
  refine ⟨8 * (C + K * (TubeMass.mass n * K)) * 2^n,by positivity,?_⟩
  intro ι s θ m T S R j H ε d G Φ f a l r hR hS hSn hRS hj hj' hg hε hp hcard hθ hsep
    hcov hΦ hf ha
  have h1 : 1 ≤ R := by linarith
  have hr₀ := zero_lt_one.trans_le h1
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hu : l ≤ 1.01 := by
    have h : (S^2)⁻¹ ≤ (100:ℝ)⁻¹ :=
      (inv_le_inv₀ (by nlinarith) (by norm_num)).mpr (by nlinarith)
    unfold l
    linarith
  obtain ⟨hr,hr'⟩ := TubePlateau.radius hl hu hr₀ hj hj'
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hs : R/2 ≤ r/l := by
    apply (le_div_iff₀ hl').mpr
    unfold r
    linarith only [hr,mul_le_mul_of_nonneg_right hu hr₀.le,hr₀]
  have hs' : r ≤ 2*R := hr'.trans (mul_le_mul_of_nonneg_right (by norm_num) hr₀.le)
  obtain ⟨h₀,h₁,hc,hsup,_,hk,_⟩ := hcov
  obtain ⟨_,_,hi,hb⟩ := hmain s θ hg hε (h1.trans hRS) h1 hs hs' hp hθ hsep
    (fun i => main r l (m i)) hk
  choose! a' b hspec _ hrep herr using fun i h =>
    TubePackets.compare hg hε (by norm_num : (0:ℝ) ≤ 24) hR hS hSn hr hr' (hθ i h)
      (hc i h).continuous (h₀ i h) (h₁ i h) (hsup i h) hΦ hf (hk i h)
  have hd (i) (h : i ∈ s) : (∫ x, ‖(b i - a i) x‖^2) ≤ (S^2)⁻¹ := by
    have he : a i = a' i := by
      apply OuterProjectionFourier.fourier.injective
      apply Lp.ext
      filter_upwards [ha i h,hspec i h] with ξ h₁ h₂
      exact h₁.trans h₂.symm
    rw [he]
    exact herr i h
  obtain ⟨hi',hb'⟩ := stable hn hK h1 hRS hθ hcard hrep hd hi hb
  refine ⟨hi',hb'.trans_eq ?_⟩
  rw [div_pow,pow_mul]
  field_simp
  ring

end
end SedenionicHopf.TubeCentered
