import SedenionicHopf.DampCoverNet
import SedenionicHopf.DampCoverProfile

/-!
# A nonnegative cover of the centered unit bands in Theorem 20.17
-/

namespace SedenionicHopf.DampCover

open MeasureTheory EuclideanWirtinger Metric Packet
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

open DampCoverProfile

theorem radius {R l j : ℝ} (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    (hj : 0 ≤ j) (ht : j ≤ R^2/2) :
    (1/2)*R ≤ l * Real.sqrt (R^2-j) ∧ l * Real.sqrt (R^2-j) ≤ 2*R :=
  DampCoverNet.radius hR hl hu hj ht

/-- The Gaussian reweighting can be included in the regular symbol,
while the unweighted multipliers form a nonnegative cover. -/
theorem cover :
    ∃ M A : ℝ, 0 < M ∧ 0 < A ∧ ∀ {R l j : ℝ}, 1 ≤ R → 1 ≤ l → l ≤ 2 →
      0 ≤ j → j ≤ R^2/2 →
      let r := l * Real.sqrt (R^2-j)
      ∃ (s : Finset E) (m : E → E → ℝ),
        (∀ θ ∈ s, ‖θ‖ = 1) ∧
        (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) ∧
        (∀ θ ∈ s, ∀ ξ, 0 ≤ m θ ξ) ∧
        (∀ θ ∈ s, ∀ ξ, m θ ξ ≤ 1) ∧
        (∀ θ ∈ s, Continuous (m θ)) ∧
        (∀ θ ∈ s, ∀ ξ, m θ ξ ≠ 0 → ξ ∈ cap R r M θ) ∧
        (∀ θ ∈ s, Regular R r M A θ (fun ξ =>
          (m θ ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)/(2*l)))) ∧
        ∀ ξ ∈ RestrictBands.thin R l j, 1 ≤ ∑ θ ∈ s, m θ ξ := by
  obtain ⟨A,hA,ha⟩ := regular
  refine ⟨19,A,by norm_num,hA,?_⟩
  intro R l j hR hl hu hj ht r
  have h := zero_lt_one.trans_le hR
  obtain ⟨s,hs,hsep,hn⟩ := DampCoverNet.net h
  obtain ⟨hr,hr'⟩ := radius hR hl hu hj ht
  refine ⟨s,multiplier R r,hs,hsep,fun _ _ _ => (bounds _ _ _ _).1,
    fun _ _ _ => (bounds _ _ _ _).2,fun _ _ => continuous_multiplier _ _ _,
    fun _ _ _ => DampCoverProfile.support h,
    fun θ hθ => ha hR ((by positivity : 0 ≤ (1/2)*R).trans hr) hr' hl θ (hs θ hθ),?_⟩
  intro ξ hξ
  obtain ⟨θ,hθ,hcap⟩ := DampCoverNet.band hR hl hu hj ht s hs hn ξ hξ
  exact (one h hcap).symm.trans_le
    (Finset.single_le_sum (f := fun φ => multiplier R r φ ξ)
      (fun _ _ => (bounds _ _ _ _).1) hθ)

end
end SedenionicHopf.DampCover
