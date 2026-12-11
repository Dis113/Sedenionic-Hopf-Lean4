import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Ordering the finitely many selected samples

Injectivity of the horizontal coordinate gives an increasing enumeration.
No upper bound on the number of samples is needed.
-/

namespace SedenionicHopf.RestrictOrder

theorem enumerate {Γ : Type*} [Zero Γ] (s : Finset Γ) (u : Γ → ℤ)
    (hu : Set.InjOn u s) :
    ∃ (m : ℕ) (x : ℕ → Γ), (∀ i < m, x i ∈ s) ∧
      (∀ i, i+1 < m → u (x i) < u (x (i+1))) ∧
      ∀ F : Γ → ℝ, ∑ i ∈ s, F i = ∑ i ∈ Finset.range m, F (x i) := by
  classical
  letI : LinearOrder s := LinearOrder.lift' (fun i : s => u i)
    (fun i j h => Subtype.ext (hu i.property j.property h))
  let m := Fintype.card s
  let e : Fin m ≃o s := Fintype.orderIsoFinOfCardEq s rfl
  let x (i : ℕ) : Γ := if hi : i < m then e ⟨i,hi⟩ else 0
  have hx (i : ℕ) (hi : i < m) : x i = e ⟨i,hi⟩ := dif_pos hi
  refine ⟨m,x,?_,?_,?_⟩
  · intro i hi
    rw [hx i hi]
    exact Subtype.property _
  · intro i hi
    rw [hx i (Nat.lt_of_succ_lt hi), hx (i+1) hi]
    exact e.strictMono (show (⟨i,Nat.lt_of_succ_lt hi⟩ : Fin m) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
  · intro F
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (x i)), ← Finset.sum_attach s F,
      Finset.attach_eq_univ, ← Equiv.sum_comp e.toEquiv (fun i : s => F i)]
    exact Finset.sum_congr rfl fun i _ => congrArg F (hx i i.isLt).symm

end SedenionicHopf.RestrictOrder
