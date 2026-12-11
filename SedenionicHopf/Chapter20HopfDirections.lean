import SedenionicHopf.HopfDirections
import SedenionicHopf.HopfOverlap
import SedenionicHopf.HopfCap
import SedenionicHopf.HopfPairing
import SedenionicHopf.HopfTailCentered

/-!
# Theorem 20.19 of version 4.15. The higher-dimensional packets

The same sampled Hopf circles work simultaneously for all the centered
bands. The construction proves the first estimate of (hopfpack39), the
outward half-space estimate, and the reduction to a physical pairing.
The estimate on the square of the sum of tube averages is separate.
-/

namespace SedenionicHopf.Chapter20HopfDirections

open MeasureTheory Filter EuclideanWirtinger BargmannInput WindowDecay Finset
  HopfDirections HopfCapChart HopfOverlap OuterProjectionFourier DampPlateau
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The geometric properties of one band in the chosen direction set. -/
def Covered {ι : Type} (N : ℕ) (R l j A H : ℝ) (s : Finset ι)
    (θ : ι → E) (m : ι → E → ℝ) : Prop :=
  let r := l * Real.sqrt (R^2-j)
  (∀ i ∈ s, ∀ ξ, 0 ≤ m i ξ) ∧
  (∀ i ∈ s, ∀ ξ, m i ξ ≤ 1) ∧
  (∀ i ∈ s, ContDiff ℝ ∞ (m i)) ∧
  (∀ i ∈ s, ∀ ξ, m i ξ ≠ 0 → ξ ∈ cap R r 24 (θ i)) ∧
  (∀ i ∈ s, Regular N R r 24 A (θ i) (fun ξ => (m i ξ : ℂ))) ∧
  (∀ i ∈ s, Regular N R r 24 A (θ i) (fun ξ =>
    (m i ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)/(2*l)))) ∧
  (∀ ξ ∈ SliceBands.thin R l j, 1 ≤ ∑ i ∈ s, m i ξ) ∧
  (∀ ξ, ∃ u : Finset ι, (∀ i, i ∈ u ↔ i ∈ s ∧ ξ ∈ cap R r 24 (θ i)) ∧
      (u.card : ℝ) ≤ H) ∧
  ∀ x, ((s.filter fun i => ‖x - endpoint r l (θ i)‖ ≤ 1).card : ℝ) ≤ H

/-- Choice of directions, nonnegative cover, and both overlap bounds.
The constant controlling the derivatives is uniform for each prescribed
order N. In particular one may use N = 4(2n) + 20. -/
theorem geometry (hn : 2 ≤ n) (N : ℕ) :
    ∃ K A H : ℝ, 0 < K ∧ 0 < A ∧ 0 < H ∧ ∀ {R : ℝ}, 1 ≤ R →
    ∃ (s : Finset E) (t : Finset ℂ), Sample R K s t ∧
    ∀ {l j : ℝ}, 1 ≤ l → l ≤ 2 → 0 ≤ j → j ≤ R^2/2 →
    ∃ m : E × ℂ → E → ℝ, Covered N R l j A H (s ×ˢ t) (fun i => i.2 • i.1) m := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨K,hK,hk⟩ := sample hn
  obtain ⟨A,hA,ha⟩ := HopfCap.cover n N
  obtain ⟨U,hU,hu⟩ := caps hn (by norm_num : (0:ℝ) ≤ 24)
  obtain ⟨W,hW,hw⟩ := endpoints hn
  refine ⟨K,A,U+W,hK,hA,by positivity,?_⟩
  intro R hR
  obtain ⟨s,t,hs⟩ := hk hR
  refine ⟨s,t,hs,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hθ,hsep,hnet⟩ := hs
  intro l j hl hl' hj hj'
  let θ := fun i : E × ℂ => i.2 • i.1
  let r := l*Real.sqrt (R^2-j)
  have hr : R/2 ≤ r := by
    rw [show R/2 = (1/2)*R by ring]
    exact (DampCoverNet.radius hR hl hl' hj hj').1
  have hr' : R/2 ≤ r/l := by
    have h := (DampCoverNet.radius hR le_rfl (by norm_num) hj hj').1
    rw [one_mul] at h
    unfold r
    rw [mul_div_cancel_left₀ _ (zero_lt_one.trans_le hl).ne']
    linarith only [h]
  obtain ⟨m,h₀,h₁,hc,hm,hreg,ht,hcov⟩ := ha (θ := θ) hR hl hl' hj hj' hθ hnet
  refine ⟨m,h₀,h₁,hc,hm,hreg,ht,hcov,?_,?_⟩
  · intro ξ
    obtain ⟨u,he,hb⟩ := hu (θ := θ) hR hr hθ hsep ξ
    exact ⟨u,he,hb.trans (le_add_of_nonneg_right hW.le)⟩
  · intro x
    exact (hw (θ := θ) hR hr' hθ hsep x).trans (le_add_of_nonneg_left hU.le)

/-- Apply the cover to the actual centered spectrum. The constants and
the lower threshold on Q are independent of the map and the band index. -/
theorem packets (hn : 2 ≤ n) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hμ : 0 < μ) (C : ℝ) (p N : ℕ) :
    ∃ K A H D : ℝ, 0 < K ∧ 0 < A ∧ 0 < H ∧ 0 < D ∧ ∀ᶠ Q : ℝ in atTop,
    let S := width κ Q
    let R := Real.sqrt (μ * Q + 1)
    let l := 1 + (S^2)⁻¹
    let V := (S^2/2)^n
    ∃ (s : Finset E) (t : Finset ℂ), Sample R K s t ∧
    ∀ j : ℕ, (j:ℝ) ≤ R^2/2 →
    let r := l*Real.sqrt (R^2-j)
    let θ := fun i : E × ℂ => i.2 • i.1
    ∃ m : E × ℂ → E → ℝ, Covered N R l j A H (s ×ˢ t) θ m ∧
    ∀ {d : ℕ} {G : E → Source d} {Φ : E → ℂ},
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∃ (f : L²) (a : E × ℂ → L²), Integrable f ∧
        (∫ x, ‖f x‖) = factor R r l * (∫ x, ‖Φ x‖) ∧
        (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
        (∀ i ∈ s ×ˢ t, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) ∧
        (∑ i ∈ s ×ˢ t, ∫ ξ in {ξ | r-(24+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D*V ∧
        (∑ i ∈ s ×ˢ t, ∫ x, ‖a i x‖^2) ≤ D*V ∧
        SliceNeed.part R l V Φ j ≤ ‖∫ x, f x * conj (∑ i ∈ s ×ˢ t, a i x)‖ / V := by
  obtain ⟨K,A,H,hK,hA,hH,hgeo⟩ := geometry hn N
  obtain ⟨D,hD,hd⟩ := HopfTailCentered.packets hn hB hκ hμ (by norm_num : (0:ℝ) ≤ 24) C p
  refine ⟨K,A,H,D,hK,hA,hH,hD,?_⟩
  filter_upwards [hd,width_large hκ,eventually_ge_atTop (0:ℝ)] with Q hq hS hQ
  intro S R l V
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (by positivity))
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hV : 0 < V := by unfold V; positivity
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hl' : l ≤ 2 := by
    have h : (S^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS)
    unfold l
    linarith
  obtain ⟨s,t,hs,hj⟩ := hgeo hR
  refine ⟨s,t,hs,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hθ,hsep,_⟩ := hs
  intro j hj' r θ
  obtain ⟨m,hm⟩ := hj hl hl' (Nat.cast_nonneg j) hj'
  refine ⟨m,hm,?_⟩
  obtain ⟨h₀,h₁,hc,hsup,_,_,hcov,_,_⟩ := hm
  obtain ⟨hr,hr'⟩ := DampCoverNet.radius hR hl hl' (Nat.cast_nonneg j) hj'
  have hr₀ : R/2 ≤ r := by rw [show R/2 = (1/2)*R by ring]; exact hr
  intro d G Φ hg hi hΦ
  obtain ⟨f,a,hf,hN,hF,ha,ht,he⟩ := hq hg hi hΦ (θ := θ) (m := m)
    hr₀ hr' hθ hsep (fun i h => (hc i h).continuous.measurable) h₀ h₁
    (fun i h ξ hx => (hsup i h ξ hx).1)
  exact ⟨f,a,hf,hN,hF,ha,ht,he,HopfPairing.part hl hj' hV hF h₀ ha hcov⟩

end
end SedenionicHopf.Chapter20HopfDirections
