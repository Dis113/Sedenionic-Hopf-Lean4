import SedenionicHopf.SphereIntegral
import SedenionicHopf.SphereWeighted
import SedenionicHopf.SphereCutoff

/-!
# Uniform threshold estimates on one band of Theorem 20.19

The same cutoff and geometric constants work for every threshold.
The exponent D₀ = 2N + 4m + 10 reserves the fourth logarithmic
moment needed by the weighted tube integral. Here m = 2n.
-/

namespace SedenionicHopf.SphereBand

open MeasureTheory EuclideanWirtinger SpherePairing SphereIntegral
open SphereWindow (plane mass decay_bound)
open OuterProjectionFourier Chapter20HopfDirections TubeStability
open OuterBudget (Bound)
open scoped SchwartzMap FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def exponent (n : ℕ) : ℕ := 2 * Tube.order n + 4 * (2*n) + 10

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- One normalized, band-limited window with the needed polynomial decay. -/
theorem cutoff (n : ℕ) :
    ∃ (χ : 𝓢(Source n, ℝ)) (C : ℝ), 0 ≤ C ∧
      Integrable (fun x => χ x^2) ∧ (∫ x, χ x^2) = 1 ∧
      (∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (GaussianSchwartz.ofRealSchwartz χ) ξ = 0) ∧
      ∀ z, (1+‖z‖)^(exponent n + 4*n) * χ z^2 ≤ C := by
  obtain ⟨χ,hi,hN,hs⟩ := SphereCutoff.exists_window n
  obtain ⟨C,hC,hχ⟩ := decay_bound χ (Tube.order n + 6*n + 5)
  refine ⟨χ,C,hC,hi,hN,hs,?_⟩
  rwa [show exponent n + 4*n = 2 * (Tube.order n + 6*n + 5) by unfold exponent; omega]

/-- ε is the normalized L¹ mass of the centered test. The first part
bounds the absolute and complex iterated pairings. The last part
is the weighted integral on the right of the line projection estimate. -/
def Estimates (χ : E → ℝ) (R V ε K J : ℝ) (s : Finset ι) (θ : ι → E)
    (a : ι → L²) (f : L²) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ F : E → L², Continuous F ∧
      (∀ y, ∀ᵐ x, F y x = (SphereLog.H (exponent n) R A f (y,x) : ℂ)) ∧
      Averaged R (term R χ f s θ a F) (K * V * Real.sqrt (R^(2*n-2) * A * ε)) ∧
      Bound (plane n R)
        (SphereWeighted.weighted_log (Tube.order n) (exponent n) R A f
          (fun x => ∑ i ∈ s, average R (a i) (θ i) x))
        (J * V * Real.sqrt (R^(2*n-2) * ε / A))

/-- Use the cap and the two packet estimates on their original witnesses. -/
theorem estimates (hn : 2 ≤ n) {χ : 𝓢(E, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hχ : ∀ z, (1+‖z‖)^(exponent n + 4*n) * χ z^2 ≤ C)
    {R l j B P D U V : ℝ} {s : Finset ι} {θ : ι → E} {m : ι → E → ℝ}
    {f : L²} {a : ι → L²}
    (hR : 1 ≤ R) (hP : 0 ≤ P) (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 < V)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → 1/R ≤ ‖θ i - θ k‖)
    (hc : Covered (Tube.order n) R l j B P s θ m)
    (hf : Integrable f) (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (he : (∑ i ∈ s, ∫ x, ‖a i x‖^2) ≤ D * V)
    (hb : Integrable (fun x => (∑ i ∈ s, average R (a i) (θ i) x)^2))
    (hsq : (∫ x, (∑ i ∈ s, average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * V) :
    Estimates χ R V ((∫ x, ‖f x‖) / V) (SphereScale.coeff n C P D)
      (Real.sqrt (24 * (mass n)^2 * U)) s θ a f := by
  intro A hA
  let ε := (∫ x, ‖f x‖) / V
  have hε : 0 ≤ ε := div_nonneg (integral_nonneg fun _ => norm_nonneg _) hV.le
  have h1 : (∫ x, ‖f x‖) ≤ V * ε := by unfold ε; rw [mul_div_cancel₀ _ hV.ne']
  have hi := SphereIntegral.input hA hf h1
  have hr := zero_lt_one.trans_le hR
  have hd : 4*n ≤ exponent n := by unfold exponent; omega
  have hd' : 2 * Tube.order n + 8*n ≤ exponent n := by unfold exponent; omega
  have hm := (Lp.stronglyMeasurable f).measurable
  choose F hF using SphereLog.exists_height hd hr hA hm hi.1
  refine ⟨F, SphereHeightContinuity.continuous_height hr hA hF, hF, ?_, ?_⟩
  · exact SphereIntegral.damped hn hd hR hA hθ hsep hP hD hV.le hε hc ha he hf h1 hC
      χ.continuous hχ hF
  · exact SphereWeighted.normalized hn hR hA hd' hm hU hV.le hi s a θ hb hsq

end
end SedenionicHopf.SphereBand
