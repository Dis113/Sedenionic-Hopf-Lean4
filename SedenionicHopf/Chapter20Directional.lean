import SedenionicHopf.OuterSector
import SedenionicHopf.OuterTreeGlobal
import SedenionicHopf.OuterTreeScalar

/-!
# Lemma 20.18 of version 4.15. Directional testing on a thin annulus
-/

namespace SedenionicHopf.Chapter20Directional

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterLog OuterBudget OuterTree OuterTests OuterTail OuterProjectionFourier Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Normalized Lᵖ size of the physical test. -/
def eta (V p : ℝ) (f : L²) :=
  V ^ (-1 / p) * (∫ x, ‖f x‖ ^ p) ^ (1 / p)

private theorem powers {u L p : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) :
    Real.sqrt (u ^ p) = u ^ (p / 2) ∧
    Real.sqrt (Real.sqrt (L * u ^ p)) = (L * u ^ p) ^ (1/4:ℝ) := by
  constructor
  · rw [Real.sqrt_eq_rpow,← Real.rpow_mul hu]
    ring_nf
  · rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num

/-- Directional testing, equation (outertest34). The geometric parameters
and a common upper bound for the three energy constants are fixed first.
The conclusion is uniform even in p on the closed interval [1,2].
The Fourier transform is the unitary extension on complex L². -/
theorem lemma_20_18 {c δ M D : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r V p : ℝ},
      1 ≤ R → δ * R ≤ r → r ≤ 2 * R → 0 < V → 1 ≤ p → p ≤ 2 →
      ∀ (s : Finset ι) (θ : ι → E) (a : ι → L²) (f : L²),
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ D * V →
      Integrable (fun x => (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) →
      (∫ x, (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) ≤ D * V * Real.log (2*R) →
      Integrable (fun x => ‖f x‖ ^ p) →
      (∑ i ∈ s, ∫ ξ in {ξ | r - (M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D * V →
      ∀ A : ℝ, 0 < A →
      let L := Real.log (2*R)
      ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ / V ≤
        K * (L * A * (eta V p f / A) ^ (p/2) +
          (L * (eta V p f / A) ^ p) ^ (1/4:ℝ)) := by
  obtain ⟨G,N,hG,hN,hglobal⟩ := global_bound hc hδ hM
  obtain ⟨C,J,hC,hJ,hsector⟩ := OuterSector.sector hM
  have hc' := levelCost_pos (show 1 ≤ 1 + 8/c by
    exact le_add_of_nonneg_right (by positivity))
  obtain ⟨K,hK,hscale⟩ := scalar hD hN hc' hJ hC
  refine ⟨G * K,mul_pos hG hK,?_⟩
  intro ι R r V p hR hr hr' hV hp hp' s θ a f hθ hsep ha hu hi hw hf hd A hA L
  have hl : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by linarith only [hR])
  have hl' := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le.trans hl
  have hn : 0 ≤ ∫ x, ‖f x‖ ^ p := integral_nonneg fun _ => by positivity
  have he : 0 ≤ eta V p f / A := by unfold eta; positivity
  let x := (eta V p f / A)^p
  have hx : 0 ≤ x := Real.rpow_nonneg he _
  have hi' : Bound volume (power p A f) (V*x) := by
    obtain ⟨hi',he'⟩ := power_integral hA hf
    exact ⟨hi',power_nonneg hA p f,(he'.trans
      (normalize_eta hn hV hA (zero_lt_one.trans_le hp))).le⟩
  let B := K * V * (L * A * Real.sqrt x + Real.sqrt (Real.sqrt (L*x)))
  have hB : 0 ≤ B := by unfold B; positivity
  have h := hglobal hR hr hr' hB s θ a f hθ hsep ha hu
    ⟨hi,fun _ => sq_nonneg _,hw⟩ hd
  have ht : ‖∫ z, f z * conj (∑ i ∈ s, a i z)‖ ≤ G * B := by
    apply h
    intro m φ b hm hφ hb ho hover hu' hw' hd'
    exact (hsector hR hA hp hp' hi' hφ hb ho hN.le hover hu' hw' hd').trans
      (hscale hA hV hl hx hm)
  obtain ⟨h1,h2⟩ := powers (p := p) he hl'
  rw [div_le_iff₀ hV,← h1,← h2]
  exact ht.trans_eq (by unfold B x; ring)

end
end SedenionicHopf.Chapter20Directional
