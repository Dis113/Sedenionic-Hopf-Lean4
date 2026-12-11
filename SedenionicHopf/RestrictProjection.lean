import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-!
# The projection inequality for Fourier restriction in Theorem 20.14

The decreasing spaces control differences of the projections of the second
factor. The increasing spaces do the same for the first factor. For each
frequency, a unitary identifies the two spaces at its index. This yields
the constant four by telescoping the two projection energies separately.
-/

namespace SedenionicHopf.RestrictProjection

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def IsProj (p : Submodule ℂ H) (x y : H) : Prop :=
  y ∈ p ∧ ∀ z ∈ p, ⟪x - y, z⟫_ℂ = 0

private theorem exists_proj [CompleteSpace H] {p : Submodule ℂ H}
    (hp : IsClosed (p : Set H)) (x : H) : ∃ y, IsProj p x y := by
  letI : CompleteSpace p := hp.completeSpace_coe
  exact ⟨p.orthogonalProjection x, (p.orthogonalProjection x).property,
    Submodule.orthogonalProjection_inner_eq_zero x⟩

private theorem energy {x y : H} (h : ⟪x - y, y⟫_ℂ = 0) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - y) y h
  rw [sub_add_cancel] at he
  rw [eq_sub_iff_add_eq, sq, sq, sq]
  exact he.symm

private theorem proj_le {p : Submodule ℂ H} {x y : H} (h : IsProj p x y) :
    ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sub_nonneg, ← energy (h.2 y h.1)]
  exact sq_nonneg _

private theorem increment {p q : Submodule ℂ H} {x y z : H}
    (hp : IsProj p x y) (hq : IsProj q x z) (hle : p ≤ q) :
    ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - ‖y‖ ^ 2 := by
  apply energy
  have h₁ := hp.2 y hp.1
  have h₂ := hq.2 y (hle hp.1)
  rw [inner_sub_left, sub_eq_zero] at h₁ h₂ ⊢
  exact h₂.symm.trans h₁

private theorem split_inner {p p' q q' : Submodule ℂ H} {U : H ≃ₗᵢ[ℂ] H}
    {g h P P' Q Q' : H} (hP : IsProj p h P) (hP' : IsProj p' h P')
    (hQ : IsProj q g Q) (hQ' : IsProj q' g Q')
    (hh : U h ∈ q') (hu : ∀ x : H, x ∈ p ↔ U x ∈ q)
    (hg : ∀ x ∈ p', ⟪U x, g⟫_ℂ = 0) :
    ⟪U h, g⟫_ℂ = ⟪U h, Q' - Q⟫_ℂ + ⟪U (P - P'), g⟫_ℂ := by
  have h₁ := inner_eq_zero_symm.mp (hQ'.2 _ hh)
  have h₂ := inner_eq_zero_symm.mp (hQ.2 _ ((hu _).mp hP.1))
  have hmem : U.symm Q ∈ p := (hu _).mpr (by rw [U.apply_symm_apply]; exact hQ.1)
  have h₃ : ⟪U (h - P), Q⟫_ℂ = 0 := by
    simpa only [U.apply_symm_apply] using
      (U.inner_map_map (h - P) (U.symm Q)).trans (hP.2 _ hmem)
  rw [inner_sub_right, sub_eq_zero] at h₁ h₂
  rw [map_sub, inner_sub_left, sub_eq_zero] at h₃
  rw [inner_sub_right, map_sub, inner_sub_left, hg _ hP'.1, sub_zero,
    h₃, h₂, sub_add_cancel, h₁]

private theorem step {p p' q q' : Submodule ℂ H} {U : H ≃ₗᵢ[ℂ] H}
    {g h P P' Q Q' : H} (hP : IsProj p h P) (hP' : IsProj p' h P')
    (hQ : IsProj q g Q) (hQ' : IsProj q' g Q')
    (hp : p' ≤ p) (hq : q ≤ q') (hh : U h ∈ q')
    (hu : ∀ x : H, x ∈ p ↔ U x ∈ q) (hg : ∀ x ∈ p', ⟪U x, g⟫_ℂ = 0) :
    ‖⟪U h, g⟫_ℂ‖ ^ 2 ≤
      2 * (‖h‖ ^ 2 * (‖Q'‖ ^ 2 - ‖Q‖ ^ 2) + (‖P‖ ^ 2 - ‖P'‖ ^ 2) * ‖g‖ ^ 2) := by
  rw [split_inner hP hP' hQ hQ' hh hu hg]
  have hsum := (norm_add_le ⟪U h, Q' - Q⟫_ℂ ⟪U (P - P'), g⟫_ℂ).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [U.norm_map, U.norm_map] at hsum
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (add_sq_le.trans ?_)
  rw [mul_pow, mul_pow, increment hQ hQ' hq, increment hP' hP hp]

/-- The squared coefficient sum for a finite list satisfying the two
nested-space inclusions and exterior orthogonality. -/
theorem bound [CompleteSpace H] (m : ℕ) (p q : ℕ → Submodule ℂ H)
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (g h : H)
    (hp : ∀ i, IsClosed (p i : Set H)) (hq : ∀ i, IsClosed (q i : Set H))
    (hp' : ∀ i < m, p (i+1) ≤ p i) (hq' : ∀ i < m, q i ≤ q (i+1))
    (hh : ∀ i < m, U i h ∈ q (i+1))
    (hu : ∀ i < m, ∀ x : H, x ∈ p i ↔ U i x ∈ q i)
    (hg : ∀ i < m, ∀ x ∈ p (i+1), ⟪U i x, g⟫_ℂ = 0) :
    ∑ i ∈ Finset.range m, ‖⟪U i h, g⟫_ℂ‖ ^ 2 ≤ 4 * ‖g‖ ^ 2 * ‖h‖ ^ 2 := by
  choose P hP using fun i => exists_proj (hp i) h
  choose Q hQ using fun i => exists_proj (hq i) g
  have hs := Finset.sum_le_sum (s := Finset.range m) fun i hi => by
    have hlt := Finset.mem_range.mp hi
    exact step (hP i) (hP (i+1)) (hQ i) (hQ (i+1)) (hp' i hlt) (hq' i hlt)
      (hh i hlt) (hu i hlt) (hg i hlt)
  apply hs.trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_range_sub (fun i => ‖Q i‖ ^ 2), Finset.sum_range_sub' (fun i => ‖P i‖ ^ 2)]
  have h₁ := (sub_le_self _ (sq_nonneg ‖Q 0‖)).trans (proj_le (hQ m))
  have h₂ := (sub_le_self _ (sq_nonneg ‖P m‖)).trans (proj_le (hP 0))
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖h‖),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖g‖)]

end SedenionicHopf.RestrictProjection
