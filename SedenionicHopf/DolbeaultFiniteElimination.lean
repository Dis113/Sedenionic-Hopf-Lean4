import SedenionicHopf.DolbeaultMaps

/-!
# Finite elimination of the actual Dolbeault components

This module isolates the finite induction used after the literal
one-coordinate integral operator has been proved.  All derivatives and
closedness identities are the actual Fréchet antiholomorphic derivatives.
The coordinate-step premise is instantiated by the Cauchy--Green operator
in the polydisk construction.
-/

namespace SedenionicHopf.DolbeaultFiniteElimination

open Set Filter
open scoped ContDiff Topology
open DolbeaultDerivative

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

omit [IsScalarTower ℝ ℂ V] in
/-- Finite coordinate elimination. The step supplies its actual right
inverse and preserves the components already proved to vanish. -/
theorem exists_potential_of_coordinate_steps {n : ℕ}
    (D : ℕ → Set V) (hD : ∀ k, IsOpen (D k))
    (hmono : ∀ k, D (k + 1) ⊆ D k)
    (e : Fin n → V) (α : Fin n → V → ℂ)
    (hα : ∀ i, ContDiffOn ℝ ∞ (α i) (D 0))
    (hclosed : ∀ i j x, x ∈ D 0 →
      dbar (α i) x (e j) = dbar (α j) x (e i))
    (hstep : ∀ (j : Fin n) (a : V → ℂ),
      ContDiffOn ℝ ∞ a (D j.val) →
      (∀ i : Fin n, i.val < j.val → ∀ x ∈ D j.val, dbar a x (e i) = 0) →
      ∃ v : V → ℂ, ContDiffOn ℝ ∞ v (D (j.val + 1)) ∧
        (∀ x ∈ D (j.val + 1), dbar v x (e j) = a x) ∧
        (∀ i : Fin n, i.val < j.val → ∀ x ∈ D (j.val + 1),
          dbar v x (e i) = 0)) :
    ∃ u : V → ℂ, ContDiffOn ℝ ∞ u (D n) ∧
      ∀ (i : Fin n) x, x ∈ D n → dbar u x (e i) = α i x := by
  have hsub : ∀ k, D k ⊆ D 0 := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact (hmono k).trans ih
  have hind : ∀ k, k ≤ n → ∃ u : V → ℂ, ContDiffOn ℝ ∞ u (D k) ∧
      ∀ (i : Fin n), i.val < k → ∀ x ∈ D k, dbar u x (e i) = α i x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
      intro i hi
      omega
    | succ k ih =>
      intro hk
      obtain ⟨g, hg, hgsol⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      let a : V → ℂ := fun y => α j y - dbar g y (e j)
      have hgd : ContDiffOn ℝ ∞ (fun y => dbar g y (e j)) (D k) :=
        contDiffOn_dbar (hD k) hg (by simp) (e j)
      have ha : ContDiffOn ℝ ∞ a (D k) := (hα j |>.mono (hsub k)).sub hgd
      have hg₂ {x : V} (hx : x ∈ D k) : ContDiffAt ℝ 2 g x :=
        (hg.contDiffAt ((hD k).mem_nhds hx)).of_le
          (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
      have hprev : ∀ i : Fin n, i.val < j.val → ∀ x ∈ D j.val,
          dbar a x (e i) = 0 := by
        intro i hi x hx
        have hevent : (fun y => dbar g y (e i)) =ᶠ[𝓝 x] α i := by
          filter_upwards [(hD k).mem_nhds hx] with y hy
          exact hgsol i hi y hy
        have hαD : DifferentiableAt ℝ (α j) x :=
          ((hα j).contDiffAt ((hD 0).mem_nhds (hsub k hx))).differentiableAt (by simp)
        have hgD : DifferentiableAt ℝ (fun y => dbar g y (e j)) x :=
          (hasFDerivAt_dbar (hg₂ hx) (e j)).differentiableAt
        change dbar (fun y => α j y - dbar g y (e j)) x (e i) = 0
        rw [dbar_sub hαD hgD, hclosed j i x (hsub k hx),
          dbar_comm (hg₂ hx) (e j) (e i), dbar_congr_of_eventuallyEq hevent]
        exact sub_self _
      obtain ⟨v, hv, hvown, hvprev⟩ := hstep j a ha hprev
      refine ⟨fun x => g x + v x, (hg.mono (hmono k)).add hv, ?_⟩
      intro i hi x hx
      have hgD : DifferentiableAt ℝ g x :=
        (hg.contDiffAt ((hD k).mem_nhds (hmono k hx))).differentiableAt (by simp)
      have hvD : DifferentiableAt ℝ v x :=
        (hv.contDiffAt ((hD (k + 1)).mem_nhds hx)).differentiableAt (by simp)
      rw [dbar_add hgD hvD]
      by_cases hik : i.val < k
      · rw [hgsol i hik x (hmono k hx), hvprev i hik x hx, add_zero]
      · have hij : i = j := Fin.ext (by dsimp [j]; omega)
        subst i
        rw [hvown x hx]
        dsimp only [a]
        ring
  obtain ⟨u, hu, hsol⟩ := hind n le_rfl
  exact ⟨u, hu, fun i x hx => hsol i i.is_lt x hx⟩

end
end SedenionicHopf.DolbeaultFiniteElimination
