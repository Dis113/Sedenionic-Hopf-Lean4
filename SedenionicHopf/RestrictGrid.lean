import SedenionicHopf.RestrictArc
import SedenionicHopf.RestrictAverage
import SedenionicHopf.RestrictList

/-!
# The exterior estimate on an anisotropic grid

Using a vertical spacing of 200/R keeps each column to a single point.
The large horizontal spacing then gives the strict exterior inclusion.
All grid translations have the same constants.
-/

namespace SedenionicHopf.RestrictGrid

open RestrictArc RestrictAverage
open scoped InnerProductSpace

variable {R l j L : ℝ}

private theorem separated {a b : ℤ} {t y : ℝ} (hab : a < b) (ht : 0 < t) :
    a * t + y + t ≤ b * t + y := by
  have h : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
  linarith only [mul_le_mul_of_nonneg_right h ht.le]

private theorem injective (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    {k : ℝ} {y : ℝ × ℝ} {s : Finset (ℤ × ℤ)}
    (hs : ∀ i ∈ s, step k (200/R) i + y ∈ arc R l j) :
    Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := by
  have ht : 0 < 200/R := by have : 0 < R := by linarith
                            positivity
  intro a ha b hb he
  have hv := vertical hR hl hl' (hs a ha) (hs b hb)
    (by change (a.1 : ℝ) * k + y.1 = (b.1 : ℝ) * k + y.1; rw [he])
  change |(a.2 : ℝ) * (200/R) + y.2 - ((b.2 : ℝ) * (200/R) + y.2)| < 200/R at hv
  rw [abs_lt] at hv
  apply Prod.ext he
  rcases lt_trichotomy a.2 b.2 with h|h|h
  · linarith only [hv.1, separated (y := y.2) h ht]
  · exact h
  · linarith only [hv.2, separated (y := y.2) h ht]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a shifted grid, the error term is the sum over all exterior samples.
Only a finite set of arc samples is required on the left. -/
theorem bound (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hL : 20 ≤ L) (hL' : L ≤ R^2/4)
    (U : (ℝ × ℝ) → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    {A : ℝ} (hg : ‖g‖^2 = A) (hh : ‖h‖^2 = A)
    (F : ℝ × ℝ → ℂ) (hF : ∀ a, ⟪U a h, g⟫_ℂ = F a) (y : ℝ × ℝ)
    (he : Summable fun i => (exterior R l L).indicator (fun z => ‖F z‖^2)
      (step (spacing j L) (200/R) i + y)) (s : Finset (ℤ × ℤ)) :
    ∑ i ∈ s, (arc R l j).indicator (fun z => ‖F z‖^2) (step (spacing j L) (200/R) i + y) ≤
      8 * A^2 + 8 * ∑' i, (exterior R l L).indicator (fun z => ‖F z‖^2)
        (step (spacing j L) (200/R) i + y) := by
  classical
  let d := step (spacing j L) (200/R)
  let X (i : ℤ × ℤ) := d i + y
  let E := X ⁻¹' exterior R l L
  let T := X ⁻¹' arc R l j
  let r := s.filter (· ∈ T)
  have hs (i) (hi : i ∈ r) : X i ∈ arc R l j := (Finset.mem_filter.mp hi).2
  have hi := injective hR hl hl' hs
  have heq (B : Set (ℝ × ℝ)) (i : ℤ × ℤ) :
      B.indicator (fun z => ‖F z‖^2) (step (spacing j L) (200/R) i + y) =
      (X ⁻¹' B).indicator (fun a => ‖F (X a)‖^2) i := by
    change B.indicator _ (X i) = _
    by_cases ha : X i ∈ B <;> simp [ha]
  simp_rw [heq] at he ⊢
  rw [Finset.sum_indicator_eq_sum_filter]
  refine RestrictList.bound (fun i => U (d i)) g (U y h) (by
    intro a b v
    simp only [hU, map_add]) hg (by rw [LinearIsometryEquiv.norm_map, hh])
      (fun a => F (X a)) (fun a => by rw [hU,hF]) r Prod.fst hi
      (fun i => X ⁻¹' G R l j L (X i)) E ?_ ?_ he
  · intro i hi hi'
    have h₁ := (hs i hi).1
    change R^2 + L < ((X i).1^2 + (X i).2^2) / l^2 at hi'
    linarith only [hi', h₁, hj, hL]
  · intro a ha b hb hab
    obtain ⟨h₁,h₂,h₃⟩ := inclusions hR hl hl' hj hj' hL hL' (hs a ha) (hs b hb)
      (separated hab (spacing_pos hj hL))
    refine ⟨h₁,Set.preimage_mono h₂,?_⟩
    intro z hz
    change X (z - b + a) ∈ G R l j L (X a) ∩ exterior R l L
    have hX : X (z - b + a) = X z - X b + X a := by
      simp only [X, map_add, map_sub]
      abel
    rw [hX]
    exact h₃ (X z) hz

end SedenionicHopf.RestrictGrid
