import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Overlap of integer-coordinate boxes

For each fixed displacement, the fraction of indices remaining in
the box after translation tends to one. The interior box obtained by
removing a fixed width on every face gives a uniform lower bound.
-/

namespace SedenionicHopf.KissingBoxes

open Filter
open scoped Topology

noncomputable section

/-- The integer points in a box of side length N. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ : ι => Finset.Icc (0 : ℤ) N)

theorem nonempty (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    (box ι N).Nonempty := by
  exact ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def interior (ι : Type*) [Fintype ι] [DecidableEq ι] (k N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ : ι => Finset.Icc (k : ℤ) (N - (k : ℤ)))

private theorem subset (j : ι → ℤ) {k : ℕ} (hk : ∀ i, (j i).natAbs ≤ k) (N : ℕ) :
    interior ι k N ⊆ (box ι N).filter (fun i => i - j ∈ box ι N) := by
  intro x hx
  have h (i : ι) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  apply Finset.mem_filter.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := h i
    exact Finset.mem_Icc.mpr (by omega)
  · apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := h i
    have hj := hk i
    refine Finset.mem_Icc.mpr ?_
    rw [Pi.sub_apply]
    omega

private theorem interior_ratio (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k N : ℕ) (hN : 2 * k ≤ N) :
    ((interior ι k N).card : ℝ) / ((box ι N).card : ℝ) =
      (1 - (2 * (k : ℝ)) / (N + 1)) ^ Fintype.card ι := by
  have he : ((N : ℤ) - k + 1 - k).toNat = N + 1 - 2 * k := by omega
  have he' : ((N : ℤ) + 1 - 0).toNat = N + 1 := by omega
  simp only [box, interior, Fintype.card_piFinset, Int.card_Icc, he, he',
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_sub (by omega : 2 * k ≤ N + 1),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← div_pow]
  rw [sub_div, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]

/-- The overlap tends to full density for every fixed displacement. -/
theorem overlap (j : ι → ℤ) :
    Tendsto (fun N : ℕ => ↑((box ι N).filter (fun i => i - j ∈ box ι N)).card /
      ((box ι N).card : ℝ)) atTop (𝓝 1) := by
  let k := Finset.univ.sup (fun i => (j i).natAbs)
  have hk (i : ι) : (j i).natAbs ≤ k := Finset.le_sup (f := fun a => (j a).natAbs) (Finset.mem_univ i)
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      (1 - (2 * (k : ℝ)) / (N + 1)) ^ Fintype.card ι) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_const_nhds (x := 2 * (k : ℝ)) |>.div_atTop ht)).pow (Fintype.card ι)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 * k)] with N hN
    rw [← interior_ratio ι k N hN]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (subset j hk N)))
      (by positivity)
  · refine Eventually.of_forall fun N => ?_
    have hp : 0 < ((box ι N).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (nonempty ι N)
    exact (div_le_one hp).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

omit [DecidableEq ι] in
private theorem reindex (F : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) :
    (∑ i ∈ F, ∑ j ∈ F, g (i-j)) / (F.card : ℝ) =
      ∑' k : ι → ℤ, ((F.filter fun i => i - k ∈ F).card : ℝ) / (F.card : ℝ) * g k := by
  let u (i k : ι → ℤ) : ℝ := if i - k ∈ F then g k else 0
  have hu (i : ι → ℤ) : Summable (u i) := by
    refine summable_of_ne_finset_zero (s := F.image (fun j => i - j)) ?_
    intro k hk
    have hn : i - k ∉ F := fun h => hk (Finset.mem_image.mpr ⟨i-k,h,sub_sub_cancel i k⟩)
    exact if_neg hn
  have he (i : ι → ℤ) : ∑ j ∈ F, g (i-j) = ∑' k, u i k := by
    rw [← (Equiv.subLeft i).tsum_eq, tsum_eq_sum (s := F)]
    · exact Finset.sum_congr rfl fun j hj => by simp [u,hj]
    · intro k hk
      simp [u,hk]
  have hc (k : ι → ℤ) : (∑ i ∈ F, u i k) =
      ((F.filter fun i => i-k ∈ F).card : ℝ) * g k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (f := u) (s := F) (fun i _ => hu i), ← tsum_div_const]
  exact tsum_congr fun k => by rw [hc, div_mul_eq_mul_div]

private theorem average_limit (g : (ι → ℤ) → ℝ) {b : ℝ} (hg : HasSum g b) :
    Tendsto (fun N : ℕ =>
      (∑ i ∈ box ι N, ∑ j ∈ box ι N, g (i-j)) / ((box ι N).card : ℝ)) atTop (𝓝 b) := by
  simp_rw [reindex]
  rw [← hg.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence hg.summable.norm
  · intro j
    simpa only [one_mul] using (overlap j).mul_const (g j)
  · refine Eventually.of_forall fun N j => ?_
    have h : 0 < ((box ι N).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (nonempty ι N)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) h.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h).mpr
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)))

omit [DecidableEq ι] in
/-- Pass from the finite positive type inequality to a finite one-sided
Poisson estimate. Only the lower kernel needs to be summable. -/
theorem finite_bound (g f : (ι → ℤ) → ℝ) {b : ℝ} (hg : HasSum g b)
    (hp : ∀ F : Finset (ι → ℤ), ∑ i ∈ F, ∑ j ∈ F, g (i-j) ≤ ∑ i ∈ F, ∑ j ∈ F, f (i-j))
    (s : Finset (ι → ℤ)) (hs : ∀ i, i ∉ s → f i ≤ 0) : b ≤ ∑ i ∈ s, f i := by
  classical
  let u (i : ι → ℤ) := if i ∈ s then f i else 0
  have hu : HasSum u (∑ i ∈ s, f i) := by
    have h : ∀ i ∉ s, u i = 0 := fun _ hi => if_neg hi
    have he : ∑' i, u i = ∑ i ∈ s, f i := by
      rw [tsum_eq_sum h]
      exact Finset.sum_congr rfl fun i hi => if_pos hi
    rw [← he]
    exact (summable_of_ne_finset_zero h).hasSum
  have hl (i : ι → ℤ) : f i ≤ u i := by
    by_cases hi : i ∈ s
    · exact (if_pos hi).symm.le
    · exact (hs i hi).trans_eq (if_neg hi).symm
  apply le_of_tendsto_of_tendsto (average_limit g hg) (average_limit u hu)
  refine Eventually.of_forall fun N => div_le_div_of_nonneg_right ((hp _).trans ?_) (by positivity)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hl _

end
end SedenionicHopf.KissingBoxes
