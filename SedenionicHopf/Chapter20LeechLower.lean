import SedenionicHopf.Chapter20QuadraticLower
import SedenionicHopf.Chapter20SpecialLattices

/-!
# The lower bound of Theorem 20.2 for the Leech lattice

The coefficient uses the cardinality of the actual shortest shell in
integer coordinates. LeechShell.card_shell evaluates this cardinality.
-/

namespace SedenionicHopf.Chapter20LeechLower

open Metric EuclideanWirtinger FourierPositive PolarizedMultiplier PolarizedSpan
  PolarizedLeechBasis Chapter20SpecialLattices Chapter20QuadraticLower
open scoped FourierTransform Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem finite : {i | ‖point basis i‖ ^ 2 = 4}.Finite := by
  have hj : Function.Injective (point basis) := by
    intro i j hij
    apply (pointEquiv basis).injective
    exact Subtype.ext (by simpa only [coe_pointEquiv] using hij)
  have h := ZSpan.setFinite_inter basis
    (isBounded_closedBall (x := (0 : Source 12)) (r := 2))
  refine (h.preimage hj.injOn).subset ?_
  intro i hi
  change ‖point basis i‖ ^ 2 = 4 at hi
  exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith), point_mem_span basis i⟩

/-- All shortest nonzero vectors of the explicit Leech basis. -/
def shell : Finset (Fin 24 → ℤ) := finite.toFinset

theorem mem_shell (i : Fin 24 → ℤ) : i ∈ shell ↔ ‖point basis i‖ ^ 2 = 4 :=
  finite.mem_toFinset

theorem card_pos : 0 < shell.card := by
  obtain ⟨i,_,hi⟩ := leech_minimum_attained
  exact Finset.card_pos.mpr ⟨i,(mem_shell i).mpr hi⟩

/-- The sharp radial test at radius two gives the quantitative global
and local lower bounds in complex dimension twelve. -/
theorem leech {g : SchwartzMap (Source 12) ℂ} {r : ℝ → ℝ}
    (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, 2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    lower 12 4 shell.card := by
  have hs : ∀ x, √4 ≤ ‖x‖ → (g x).re ≤ 0 := by
    rwa [show √4 = 2 by norm_num]
  obtain ⟨a,u,ha',h0',har',hsign',hu,hsharp'⟩ :=
    rescale (by norm_num : (0 : ℝ) < 4) ha h0 har hs hrad hsharp
  exact lattice ha' h0' har' hsign' hu (by norm_num) hsharp'
    basis volume_basis shell leech_minimum mem_shell

end
end SedenionicHopf.Chapter20LeechLower
