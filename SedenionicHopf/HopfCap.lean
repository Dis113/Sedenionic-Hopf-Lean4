import SedenionicHopf.HopfCapBand
import SedenionicHopf.HopfCapProfile

/-!
# Smooth caps on higher-dimensional thin bands

The two regularity estimates share a constant chosen before the band,
the scale, the net of directions and the Gaussian parameter.
-/

namespace SedenionicHopf.HopfCap

open EuclideanWirtinger HopfCapChart HopfCapProfile
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

/-- Nonnegative multipliers covering a unit band with order N control in
scaled coordinates, both before and after the Gaussian reweighting. -/
theorem cover (n N : ℕ) [NeZero n] :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} {R l j : ℝ} {s : Finset ι} {θ : ι → Source n},
      1 ≤ R → 1 ≤ l → l ≤ 2 → 0 ≤ j → j ≤ R^2/2 →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ u : Source n, ‖u‖ = 1 → ∃ i ∈ s, ‖u-θ i‖ ≤ 2/R) →
      let r := l * Real.sqrt (R^2-j)
      ∃ m : ι → Source n → ℝ,
        (∀ i ∈ s, ∀ ξ, 0 ≤ m i ξ) ∧
        (∀ i ∈ s, ∀ ξ, m i ξ ≤ 1) ∧
        (∀ i ∈ s, ContDiff ℝ ∞ (m i)) ∧
        (∀ i ∈ s, ∀ ξ, m i ξ ≠ 0 → ξ ∈ cap R r 24 (θ i)) ∧
        (∀ i ∈ s, Regular N R r 24 A (θ i) (fun ξ => (m i ξ : ℂ))) ∧
        (∀ i ∈ s, Regular N R r 24 A (θ i) (fun ξ =>
          (m i ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)/(2*l)))) ∧
        ∀ ξ ∈ SliceBands.thin R l j, 1 ≤ ∑ i ∈ s, m i ξ := by
  obtain ⟨A,hA,ha⟩ := regular (n := n) N
  refine ⟨A,hA,?_⟩
  intro ι R l j s θ hR hl hu hj ht hθ hn r
  have hp := zero_lt_one.trans_le hR
  have hlp := zero_lt_one.trans_le hl
  obtain ⟨hr,hr'⟩ := DampCoverNet.radius hR hl hu hj ht
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ (1/2)*R).trans hr
  refine ⟨fun i => multiplier R r (θ i),
    fun _ _ _ => (bounds _ _ _ _).1, fun _ _ _ => (bounds _ _ _ _).2,
    fun _ _ => smooth _ _ _,fun i hi _ => support hp (hθ i hi),?_,?_,?_⟩
  · intro i hi
    simpa only [mul_zero,zero_div,Real.exp_zero,Complex.ofReal_one,mul_one]
      using ha hR hr₀ hr' (le_refl 0) zero_le_one (θ i) (hθ i hi)
  · intro i hi
    have he (x : ℝ) : x / (2*l) = x * l⁻¹ / 2 := by
      rw [div_eq_mul_inv,mul_inv_rev,← mul_assoc,div_eq_mul_inv]
    simp_rw [he]
    exact ha hR hr₀ hr' (inv_nonneg.mpr hlp.le) (inv_le_one_of_one_le₀ hl) (θ i) (hθ i hi)
  · intro ξ hξ
    obtain ⟨i,hi,hcap⟩ := HopfCapBand.band hR hl hu hj ht s θ hθ hn ξ hξ
    exact (one hp (hθ i hi) hcap).symm.trans_le
      (Finset.single_le_sum (f := fun k => multiplier R r (θ k) ξ)
        (fun _ _ => (bounds _ _ _ _).1) hi)

end
end SedenionicHopf.HopfCap
