import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Nested cells for the spherical tree in 20.19

Restrict an ambient half-open grid to the directions under consideration.
Dyadic coarsening respects the grid also at negative coordinates. Cells of
one parity class are separated by at least one grid width, irrespective of
which representative is picked in each cell.
-/

namespace SedenionicHopf.SphereGrid

open scoped RealInnerProductSpace

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}

def cell (e : OrthonormalBasis (Fin m) ℝ V) (d : ℝ) (x : V) : Fin m → ℤ :=
  fun j => ⌊(⟪e j, x⟫ + 2) / d⌋

def parent (k : Fin m → ℤ) : Fin m → ℤ := fun j => k j / 2

def color (k : Fin m → ℤ) : Fin m → Bool := fun j => decide (k j % 2 = 0)

private theorem bounds {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (⌊a / d⌋ : ℝ) * d ≤ a ∧ a < ((⌊a / d⌋ : ℝ) + 1) * d := by
  have h : ⌊a / d⌋ = ⌊a / d⌋ := rfl
  rwa [Int.floor_eq_iff, le_div_iff₀ hd, div_lt_iff₀ hd] at h

private theorem coarsen {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ⌊a / d⌋ / 2 = ⌊a / (2 * d)⌋ := by
  let z := ⌊a / d⌋
  have hl : 2 * (z / 2) ≤ z := by omega
  have hu : z + 1 ≤ 2 * (z / 2 + 1) := by omega
  have hl' : 2 * ((z / 2 : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hl
  have hu' : (z : ℝ) + 1 ≤ 2 * (((z / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast hu
  have hd' : 0 < 2 * d := mul_pos zero_lt_two hd
  have ha : (z : ℝ) * d ≤ a ∧ a < ((z : ℝ) + 1) * d := bounds hd a
  change z / 2 = ⌊a / (2 * d)⌋
  symm
  rw [Int.floor_eq_iff, le_div_iff₀ hd', div_lt_iff₀ hd']
  constructor
  · linarith only [ha.1, mul_le_mul_of_nonneg_right hl' hd.le]
  · linarith only [ha.2, mul_le_mul_of_nonneg_right hu' hd.le]

/-- Coarsening the index is the same as doubling the mesh. -/
theorem parent_cell (e : OrthonormalBasis (Fin m) ℝ V) {d : ℝ} (hd : 0 < d) (x : V) :
    parent (cell e d x) = cell e (2 * d) x := by
  funext j
  exact coarsen hd (⟪e j, x⟫ + 2)

variable {e : OrthonormalBasis (Fin m) ℝ V} {d : ℝ} {x y : V}

/-- The half-open cube with corner at (-2,…,-2) contains every unit vector. -/
theorem root (e : OrthonormalBasis (Fin m) ℝ V) (hx : ‖x‖ = 1) :
    cell e 4 x = 0 := by
  funext j
  have h := abs_real_inner_le_norm (e j) x
  rw [e.norm_eq_one, hx, one_mul, abs_le] at h
  change ⌊(⟪e j, x⟫ + 2) / 4⌋ = (0 : ℤ)
  rw [Int.floor_eq_iff, Int.cast_zero]
  constructor <;> linarith

/-- A dimension-dependent diameter bound for an occupied cell. -/
theorem close (hd : 0 < d) (hc : cell e d x = cell e d y) : ‖x - y‖ ≤ (m : ℝ) * d := by
  calc
    ‖x - y‖ = ‖∑ j, ⟪e j, x - y⟫ • e j‖ := congrArg norm (e.sum_repr' (x - y)).symm
    _ ≤ ∑ j, ‖⟪e j, x - y⟫ • e j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, d := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, inner_sub_right]
      have he : ⌊(⟪e j, x⟫ + 2) / d⌋ = ⌊(⟪e j, y⟫ + 2) / d⌋ := congrFun hc j
      have hx := bounds hd (⟪e j, x⟫ + 2)
      have hy := bounds hd (⟪e j, y⟫ + 2)
      rw [he] at hx
      exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem parity {i j : ℤ} (hne : i ≠ j)
    (hp : decide (i % 2 = 0) = decide (j % 2 = 0)) :
    i + 2 ≤ j ∨ j + 2 ≤ i := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    first | omega | simp [hi, hj] at hp

private theorem gap {a b : ℝ} (hd : 0 < d) (h : ⌊a / d⌋ + 2 ≤ ⌊b / d⌋) :
    d ≤ b - a := by
  have h' : (⌊a / d⌋ : ℝ) + 2 ≤ (⌊b / d⌋ : ℝ) := by exact_mod_cast h
  linarith only [(bounds hd a).2, (bounds hd b).1, mul_le_mul_of_nonneg_right h' hd.le]

/-- Distinct cells of one color leave a full mesh width between their points. -/
theorem separated (hd : 0 < d) (hne : cell e d x ≠ cell e d y)
    (hc : color (cell e d x) = color (cell e d y)) : d ≤ ‖x - y‖ := by
  obtain ⟨j, hj⟩ : ∃ j, cell e d x j ≠ cell e d y j := by
    by_contra! he
    exact hne (funext he)
  have hb : |⟪e j, x⟫ - ⟪e j, y⟫| ≤ ‖x - y‖ := by
    rw [← inner_sub_right]
    simpa only [e.norm_eq_one, one_mul] using abs_real_inner_le_norm (e j) (x - y)
  rcases parity hj (congrFun hc j) with h | h
  · have hg := gap (a := ⟪e j, x⟫ + 2) (b := ⟪e j, y⟫ + 2) hd h
    linarith only [hg, (neg_le_abs _).trans hb]
  · have hg := gap (a := ⟪e j, y⟫ + 2) (b := ⟪e j, x⟫ + 2) hd h
    linarith only [hg, (le_abs_self _).trans hb]

end

end SedenionicHopf.SphereGrid
