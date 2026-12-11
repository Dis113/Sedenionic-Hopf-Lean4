import SedenionicHopf.Chapter20ShiftedTubes
import SedenionicHopf.SphereBand
import SedenionicHopf.SphereRestriction

/-!
# Integrated spherical damping in Theorem 20.19, version 4.17

Select one real cutoff before the scale, the annulus and the target map.
The packets from (hopfpack39) retain all their earlier properties and
satisfy the absolute damped pairing estimate at every positive threshold.
The weighted tube integral here is the second inequality in the removal
step. The projection along lines is a separate estimate.
-/

namespace SedenionicHopf.Chapter20SphereDamping

open MeasureTheory Filter EuclideanWirtinger BargmannInput WindowDecay Finset
  HopfDirections Chapter20HopfDirections OuterProjectionFourier DampPlateau TubeStability
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate ContDiff SchwartzMap

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The constants T and J control the damped pairing and the weighted
tube integral, respectively. All bands use the same sampled circles.
The constant A is the regularity bound of the multipliers. The damping
threshold is quantified inside `SphereBand.Estimates`. -/
theorem bands (hn : 2 ≤ n) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hμ : 0 < μ) (C : ℝ) (p : ℕ) :
    ∃ (χ : 𝓢(E, ℝ)) (K A H D U T J : ℝ),
    Integrable (fun x => χ x^2) ∧ (∫ x, χ x^2) = 1 ∧
    (∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (GaussianSchwartz.ofRealSchwartz χ) ξ = 0) ∧
    0 < K ∧ 0 < A ∧ 0 < H ∧ 0 < D ∧ 0 < U ∧ 0 ≤ T ∧ 0 ≤ J ∧
    ∀ᶠ Q : ℝ in atTop,
    let S := width κ Q
    let R := Real.sqrt (μ * Q + 1)
    let l := 1 + (S^2)⁻¹
    let V := (S^2/2)^n
    ∃ (s : Finset E) (t : Finset ℂ), Sample R K s t ∧
    ∀ j : ℕ, (j:ℝ) ≤ R^2/2 →
    let r := l*Real.sqrt (R^2-j)
    let θ := fun i : E × ℂ => i.2 • i.1
    ∃ m : E × ℂ → E → ℝ, Covered (Tube.order n) R l j A H (s ×ˢ t) θ m ∧
    ∀ {d : ℕ} {G : E → Source d} {Φ : E → ℂ},
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∃ (f : L²) (a : E × ℂ → L²), Integrable f ∧
        (∫ x, ‖f x‖) = factor R r l * (∫ x, ‖Φ x‖) ∧
        (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
        (∀ i ∈ s ×ˢ t, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) ∧
        (∑ i ∈ s ×ˢ t, ∫ ξ in {ξ | r-(24+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D*V ∧
        (∑ i ∈ s ×ˢ t, ∫ x, ‖a i x‖^2) ≤ D*V ∧
        Integrable (fun x => (∑ i ∈ s ×ˢ t, average R (a i) (θ i) x)^2) ∧
        (∫ x, (∑ i ∈ s ×ˢ t, average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * V ∧
        SliceNeed.part R l V Φ j ≤ ‖∫ x, f x * conj (∑ i ∈ s ×ˢ t, a i x)‖ / V ∧
        SphereBand.Estimates χ R V ((∫ x, ‖f x‖) / V) T J (s ×ˢ t) θ a f ∧
        SphereRestriction.Localized χ R (r-(24+2)/R) (D*V) (s ×ˢ t) θ a f := by
  obtain ⟨χ,W,hW,hi,hnorm,hsupp,hχ⟩ := SphereBand.cutoff n
  obtain ⟨K,A,H,D,U,hK,hA,hH,hD,hU,hd⟩ :=
    Chapter20ShiftedTubes.hopfpack39 hn hB hκ hμ C p
  refine ⟨χ,K,A,H,D,U,SphereScale.coeff n W H D,Real.sqrt (24 * (SphereWindow.mass n)^2 * U),
    hi,hnorm,hsupp,hK,hA,hH,hD,hU,SphereScale.coeff_nonneg n hW H D,Real.sqrt_nonneg _,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with Q hq hQ
  intro S R l V
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (mul_nonneg hμ.le hQ.le))
  have hS : 0 < S := by unfold S width; positivity
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨s,t,hs,hj⟩ := hq
  refine ⟨s,t,hs,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hθ,hsep,_⟩ := hs
  intro j hj' r θ
  obtain ⟨m,hm,hf⟩ := hj j hj'
  refine ⟨m,hm,?_⟩
  intro d G Φ hg hΦ heq
  obtain ⟨f,a,hf',hN,hF,ha,ht,he,hb,hsq,hpart⟩ := hf hg hΦ heq
  exact ⟨f,a,hf',hN,hF,ha,ht,he,hb,hsq,hpart,
    SphereBand.estimates hn hW hχ hR hH.le hD.le hU.le hV hθ hsep hm hf' ha he hb hsq,
    SphereRestriction.localized (zero_lt_one.trans_le hR) hi hnorm hsupp hθ hm ha ht⟩

end
end SedenionicHopf.Chapter20SphereDamping
