import SedenionicHopf.RationalWidth
import SedenionicHopf.RationalDigits

/-!
# Corollary 20.21a for the explicit rational number

The kernel checks the two integer comparisons for the supplied digits.
The identification with the Laguerre construction is checked separately
by the exact integer computation in width.cpp.
-/

namespace SedenionicHopf.RationalCheck

open RationalDigits
open scoped Real

noncomputable def tau : ℝ := (num : ℝ) / den

/-- Strict enclosure of the excess over the planar constant. -/
theorem width :
    (RationalWidth.A : ℝ) < 10^124 * (tau - π/√3) ∧
      10^124 * (tau - π/√3) < (RationalWidth.A : ℝ) + 1 :=
  RationalWidth.of_cross (a := num) (b := den)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tolerance :
    0 < tau - π/√3 ∧ tau - π/√3 < 6.19 / 10^102 ∧ tau - π/√3 < 1 / 10^100 :=
  RationalWidth.tolerance width

end SedenionicHopf.RationalCheck
