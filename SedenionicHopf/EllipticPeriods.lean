import SedenionicHopf.EllipticThetaSections

/-!
# Compact representatives of elliptic translations

Reduction of the coordinates in the real basis `(1,τ)` modulo one works
simultaneously at all offsets. This lets one optimize translated averages
over a fixed compact cell.
-/

namespace SedenionicHopf.EllipticPeriods

open Complex

/-- A closed parallelogram contains representatives for all translates
of any doubly periodic real function. -/
theorem compact_cell {τ : ℂ} (ht : 0 < τ.im) {v : ℂ → ℝ}
    (h1 : ∀ z, v (z + 1) = v z) (hτ : ∀ z, v (z + τ) = v z) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ x, ∃ y ∈ K, ∀ z, v (x + z) = v (y + z) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + p.2 * τ
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
    (isCompact_Icc.prod isCompact_Icc).image hf, fun x ↦ ?_⟩
  let b := x.im / τ.im
  let a := x.re - b * τ.re
  have hx : x = (a : ℂ) + b * τ := by
    apply Complex.ext
    · simp [a]
    · simpa using (div_mul_cancel₀ x.im ht.ne').symm
  have hfract (s : ℝ) : Int.fract s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨f (Int.fract a, Int.fract b), ⟨_, ⟨hfract a, hfract b⟩, rfl⟩, fun z ↦ ?_⟩
  have hp := ((Function.Periodic.int_mul h1 ⌊a⌋).add_period
    (Function.Periodic.int_mul hτ ⌊b⌋)) (f (Int.fract a, Int.fract b) + z)
  refine Eq.trans (congrArg v ?_) hp
  simp only [f, Int.fract, ofReal_sub, ofReal_intCast]
  rw [hx]
  ring

end SedenionicHopf.EllipticPeriods
