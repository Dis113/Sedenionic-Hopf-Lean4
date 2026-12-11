import SedenionicHopf.RestrictProjection

/-!
# The exterior projection argument for a list of Fourier samples

Use the closed span of each frequency set and pull it back by the unitary
at that sample. The translated inclusion gives both the decreasing family
of pullbacks and the vanishing needed for the two projection increments.
-/

namespace SedenionicHopf.RestrictSpan

open scoped InnerProductSpace

noncomputable section

variable {Γ : Type*}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def orbit (U : Γ → H ≃ₗᵢ[ℂ] H) (h : H) (s : Set Γ) : Submodule ℂ H :=
  (Submodule.span ℂ ((fun z => U z h) '' s)).topologicalClosure

private theorem mem_orbit (U : Γ → H ≃ₗᵢ[ℂ] H) (h : H) {s : Set Γ} {z : Γ}
    (hz : z ∈ s) : U z h ∈ orbit U h s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, hz, rfl⟩)

private theorem orbit_mono (U : Γ → H ≃ₗᵢ[ℂ] H) (h : H) {s t : Set Γ}
    (hst : s ⊆ t) : orbit U h s ≤ orbit U h t :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono hst))

private def pull (V : H ≃ₗᵢ[ℂ] H) (M : Submodule ℂ H) : Submodule ℂ H :=
  M.comap V.toLinearEquiv.toLinearMap

variable [AddCommGroup Γ]

private theorem translated {U : Γ → H ≃ₗᵢ[ℂ] H} (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    {a b : Γ} {h : H} {s : Set Γ} {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hs : ∀ z ∈ s, U (z - b + a) h ∈ M)
    {v : H} (hv : U b v ∈ orbit U h s) : U a v ∈ M := by
  let V := (U b).symm.trans (U a)
  have hle : orbit U h s ≤ pull V M := by
    apply Submodule.topologicalClosure_minimal _ _ (hM.preimage V.continuous)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    change U a ((U b).symm (U z h)) ∈ M
    have he : (U b).symm (U z h) = U (z - b) h := by
      apply (U b).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hU, add_sub_cancel]
    rw [he, hU, add_comm]
    exact hs z hz
  have ht : U a ((U b).symm (U b v)) ∈ M := hle hv
  rwa [LinearIsometryEquiv.symm_apply_apply] at ht

/-- The Yudin–Fournier list inequality for an arbitrary unitary action.
The second inclusion only needs the vanishing of the translated coefficients
on the specified frequency sets. -/
theorem bound [CompleteSpace H] (m : ℕ) (x : ℕ → Γ) (G : Γ → Set Γ)
    (U : Γ → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    (hG : ∀ i, i+1 < m → x i ∈ G (x (i+1)) ∧ G (x i) ⊆ G (x (i+1)) ∧
      ∀ z ∈ G (x (i+1)), z - x (i+1) + x i ∈ G (x i) ∧
        ⟪U (z - x (i+1) + x i) h, g⟫_ℂ = 0) :
    ∑ i ∈ Finset.range m, ‖⟪U (x i) h, g⟫_ℂ‖ ^ 2 ≤ 4 * ‖g‖ ^ 2 * ‖h‖ ^ 2 := by
  let q : ℕ → Submodule ℂ H := fun i => if i < m then orbit U h (G (x i)) else ⊤
  let p : ℕ → Submodule ℂ H := fun i => if i < m then pull (U (x i)) (q i) else ⊥
  have hq : ∀ i, IsClosed (q i : Set H) := by
    intro i
    by_cases hi : i < m
    · rw [show q i = orbit U h (G (x i)) from if_pos hi]
      exact Submodule.isClosed_topologicalClosure _
    · rw [show q i = ⊤ from if_neg hi]
      exact isClosed_univ
  refine RestrictProjection.bound m p q (fun i => U (x i)) g h ?_ hq ?_ ?_ ?_ ?_ ?_
  · intro i
    by_cases hi : i < m
    · simp only [p, if_pos hi]
      exact (hq i).preimage (U (x i)).continuous
    · simp only [p, if_neg hi]
      exact isClosed_singleton
  · intro i hi
    by_cases hj : i+1 < m
    · simp only [p, q, if_pos hi, if_pos hj]
      intro v hv
      exact translated (a := x i) (b := x (i+1)) (h := h) (s := G (x (i+1)))
        (M := orbit U h (G (x i))) hU (Submodule.isClosed_topologicalClosure _)
        (fun z hz => mem_orbit U h (((hG i hj).2.2 z hz).1)) hv
    · simp only [p, if_neg hj]
      exact bot_le
  · intro i hi
    by_cases hj : i+1 < m
    · simp only [q, if_pos hi, if_pos hj]
      exact orbit_mono _ _ (hG i hj).2.1
    · simp only [q, if_neg hj]
      exact le_top
  · intro i _
    by_cases hj : i+1 < m
    · simp only [q, if_pos hj]
      exact mem_orbit _ _ (hG i hj).1
    · simp only [q, if_neg hj]
      exact Submodule.mem_top
  · intro i hi v
    simp only [p, if_pos hi]
    exact Iff.rfl
  · intro i _ v hv
    by_cases hj : i+1 < m
    · simp only [p, q, if_pos hj] at hv
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      exact translated (a := x i) (b := x (i+1)) (h := h) (s := G (x (i+1))) hU
        (Submodule.isClosed_orthogonal _)
        (fun z hz => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          ((hG i hj).2.2 z hz).2) hv
    · simp only [p, if_neg hj, Submodule.mem_bot] at hv
      rw [hv, map_zero, inner_zero_left]

end
end SedenionicHopf.RestrictSpan
