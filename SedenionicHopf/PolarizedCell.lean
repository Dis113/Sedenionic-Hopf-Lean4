import SedenionicHopf.PolarizedMultiplier
import SedenionicHopf.PeriodicPotential

/-!
# Compact representatives in a real lattice basis

Reduce the real coordinates modulo one. This supplies the compactness
needed for the quantitative mean bound in every complex dimension.
-/

namespace SedenionicHopf.PolarizedCell

open EuclideanWirtinger PeriodicPotential PolarizedMultiplier

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Every vector differs from a point of the closed cell by an integer
combination of the prescribed basis vectors. -/
theorem compact_representatives (b : Basis ι ℝ (Source n)) :
    ∃ K : Set (Source n), IsCompact K ∧ ∀ x : Source n,
      ∃ y ∈ K, ∃ r : ι → ℤ, x = y + point b r := by
  let A : (ι → ℝ) → Source n := fun a => ∑ i, a i • b i
  have ha : Continuous A := by unfold A; fun_prop
  refine ⟨A '' Set.Icc 0 1, isCompact_Icc.image ha, fun x => ?_⟩
  let a := fun i => Int.fract (b.repr x i)
  have h : a ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  refine ⟨A a, ⟨a, h, rfl⟩, fun i => ⌊b.repr x i⌋, ?_⟩
  refine (b.sum_repr x).symm.trans ?_
  unfold A point
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he (r : ℤ) : (r : ℂ) • b i = (r : ℝ) • b i := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp
  rw [he, ← add_smul, show a i + (⌊b.repr x i⌋ : ℝ) = b.repr x i by
    exact sub_add_cancel _ _]

theorem compact_log (b : Basis ι ℝ (Source n)) {v : Source n → ℝ}
    (hv : ∀ r, Function.Periodic v (point b r)) :
    HasCompactCell (fun z => Real.log (v z)) := by
  obtain ⟨K, hK, h⟩ := compact_representatives b
  refine ⟨K, hK, fun x => ?_⟩
  obtain ⟨y, hy, r, rfl⟩ := h x
  refine ⟨y, hy, fun z => ?_⟩
  dsimp only
  rw [add_right_comm, hv r]

end
end SedenionicHopf.PolarizedCell
