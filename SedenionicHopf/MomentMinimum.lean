import SedenionicHopf.MomentLaw

/-!
# Existence of the planar dimension minima in Corollary 20.20

The hexagonal competitors give a finite first admissible dimension at
every positive tolerance. The lower rate is used only to propagate
strict positivity of the optimal moment error to all dimensions.
-/

namespace SedenionicHopf.MomentMinimum

open Filter ProjectiveCapacity
open scoped ENNReal Topology Real

theorem error_pos {p : ℝ≥0∞} (hr : MomentLaw.Rates p) (d : ℕ) :
    0 < MomentCost.error p d := by
  obtain ⟨D,hD,hd⟩ := ((MomentLaw.positive hr).and (eventually_ge_atTop d)).exists
  exact hD.trans_le (MomentCost.antitone p hd)

theorem gap_pos (d : ℕ) : 0 < 1 - capacity 1 d :=
  sub_pos.mpr (Chapter20CapacityBounds.capacity_lt_one 1 d)

private theorem least {s : ℕ → ℝ} {C ε : ℝ}
    (hu : ∀ᶠ d : ℕ in atTop, s d ≤ C * d * Real.exp (-(π / √3) * d)) (hε : 0 < ε) :
    ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ s k ≤ ε} d := by
  classical
  have ht : Tendsto (fun d : ℕ => C * d * Real.exp (-(π / √3) * d)) atTop (𝓝 0) := by
    simpa only [HexagonalNormalization.r, ← neg_div, div_mul_eq_mul_div, mul_assoc, mul_zero]
      using HexagonalNormalization.dr_tendsto_zero.const_mul C
  have h : ∃ k : ℕ, 1 ≤ k ∧ s k ≤ ε := by
    obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hu.and (ht.eventually (gt_mem_nhds hε)))).exists
    exact ⟨k,hk,h₁.trans (le_of_lt h₂)⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ h' => Nat.find_min' h h'⟩

theorem error_least (p : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ MomentCost.error p k ≤ ε} d := by
  obtain ⟨C,_,hu⟩ := MomentCost.upper
  exact least (C := C) (hu.mono fun _ h => h p) hε

theorem gap_least {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ 1 - capacity 1 k ≤ ε} d := by
  obtain ⟨_,_,hu⟩ := Chapter20Hexagonal.planar_gap
  exact least hu hε

end SedenionicHopf.MomentMinimum
