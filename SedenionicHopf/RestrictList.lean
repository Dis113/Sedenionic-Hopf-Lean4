import SedenionicHopf.RestrictShift
import SedenionicHopf.RestrictSpan
import SedenionicHopf.RestrictOrder

/-!
# Restriction of matrix coefficients on an ordered finite sample

We put the unwanted coefficients, with opposite sign, in the second
summand of a Hilbert space. The resulting matrix coefficient agrees with
the original one on the sample and vanishes on the exterior set.
-/
namespace SedenionicHopf.RestrictList

open scoped InnerProductSpace

variable {Γ H : Type*} [AddCommGroup Γ] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A square-summable exterior error costs at most eight times its energy. -/
theorem bound (U : Γ → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    {A : ℝ} (hg : ‖g‖^2 = A) (hh : ‖h‖^2 = A)
    (F : Γ → ℂ) (hF : ∀ a, ⟪U a h, g⟫_ℂ = F a)
    (s : Finset Γ) (u : Γ → ℤ) (hu : Set.InjOn u s) (G : Γ → Set Γ) (E : Set Γ)
    (hs : ∀ i ∈ s, i ∉ E)
    (hG : ∀ i ∈ s, ∀ j ∈ s, u i < u j → i ∈ G j ∧ G i ⊆ G j ∧
      ∀ z ∈ G j, z - j + i ∈ G i ∩ E)
    (he : Summable (E.indicator (fun i => ‖F i‖^2))) :
    ∑ i ∈ s, ‖F i‖^2 ≤ 8 * A^2 + 8 * ∑' i, E.indicator (fun a => ‖F a‖^2) i := by
  classical
  let e := E.indicator (fun a => -F a)
  have heq : (fun i => ‖e i‖^2) = E.indicator (fun i => ‖F i‖^2) := by
    funext i
    by_cases hi : i ∈ E <;> simp [e,hi]
  obtain ⟨g',h',V,t,ht,hg',hh',hV,hc⟩ :=
    RestrictShift.augment U g h hU e (heq.symm ▸ he : Summable (fun i => ‖e i‖^2))
  rw [hg] at hg'
  rw [hh] at hh'
  rw [heq] at ht
  obtain ⟨m,x,hx,hm,hsum⟩ := RestrictOrder.enumerate s u hu
  have hz := RestrictSpan.bound m x G V g' h' hV (by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hG _ (hx i (Nat.lt_of_succ_lt hi)) _ (hx _ hi) (hm i hi)
    refine ⟨h₁,h₂,?_⟩
    intro z h
    obtain ⟨ha,hb⟩ := h₃ z h
    exact ⟨ha, by rw [hc,hF,show e _ = _ from Set.indicator_of_mem hb (fun a => -F a),
      add_neg_cancel]⟩)
  calc
    _ = ∑ i ∈ Finset.range m, ‖⟪V (x i) h', g'⟫_ℂ‖^2 := by
      rw [hsum (fun a => ‖F a‖^2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ha := hs _ (hx i (Finset.mem_range.mp hi))
      simp [hc, hF, e, ha]
    _ ≤ 4 * ‖g'‖^2 * ‖h'‖^2 := hz
    _ ≤ _ := by
      rw [hg',hh',← ht]
      nlinarith [sq_nonneg (A-t)]

end SedenionicHopf.RestrictList
