import SedenionicHopf.DolbeaultFiniteElimination
import SedenionicHopf.DolbeaultCoordinatePrimitive

/-!
# Solving the actual closed Dolbeault system on a polydisk

The potential is obtained by finitely many literal coordinate
Cauchy--Green integrals.  The hypotheses supply the actual scalar form,
its smoothness and its actual closedness, with no supplied potential or
right-inverse assumption.
-/

namespace SedenionicHopf.DolbeaultPolydisk

open Complex Set
open scoped ContDiff
open CauchyPolydisk DolbeaultDerivative DolbeaultCoordinates
  DolbeaultCoordinatePrimitive DolbeaultFiniteElimination

noncomputable section

/-- Every actual smooth closed scalar `(0,1)` form on a polydisk has a
constructed smooth potential on each strictly smaller polydisk. -/
theorem exists_potential {n : ℕ} {r R : ℝ} (hrR : r < R)
    (α : Fin n → Space n → ℂ)
    (hα : ∀ i, ContDiffOn ℝ ∞ (α i) (polydisk n R))
    (hclosed : ∀ i j x, x ∈ polydisk n R →
      dbar (α i) x (coordinateDirection j) = dbar (α j) x (coordinateDirection i)) :
    ∃ u : Space n → ℂ, ContDiffOn ℝ ∞ u (polydisk n r) ∧
      ∀ (i : Fin n) x, x ∈ polydisk n r →
        dbar u x (coordinateDirection i) = α i x := by
  have h := exists_potential_of_coordinate_steps
    (fun k => mixedPolydisk n k r R)
    (fun k => isOpen_mixedPolydisk n k r R)
    (fun _ => mixedPolydisk_succ_subset hrR.le)
    coordinateDirection α
    (by simpa only [mixedPolydisk_zero] using hα)
    (by simpa only [mixedPolydisk_zero] using hclosed)
    (by
      intro j a ha hprev
      refine ⟨coordinatePrimitive r j a, contDiffOn_coordinatePrimitive hrR j ha,
        (fun x hx => dbar_coordinatePrimitive_same hrR j ha hx), ?_⟩
      intro i hij x hx
      have hne : i ≠ j := by intro heq; subst i; exact Nat.lt_irrefl _ hij
      exact dbar_coordinatePrimitive_eq_zero hrR j ha hne (hprev i hij) hx)
  simpa only [mixedPolydisk_self] using h

end
end SedenionicHopf.DolbeaultPolydisk
