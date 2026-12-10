import SedenionicHopf.PolarizedMultiplier
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The integer span of a real basis in Proposition 20.6

The integer coordinates used for the theta multipliers parameterize the
translation subgroup bijectively. Its half-open cell is a bounded measurable
fundamental domain, and a nonempty basis gives an attained positive minimum.
-/

namespace SedenionicHopf.PolarizedSpan

open MeasureTheory Metric PolarizedMultiplier

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : Basis ι ℝ E)

/-- The integer parameterization of the lattice. -/
def pointEquiv : (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range b) :=
  (b.restrictScalars ℤ).equivFun.symm

theorem coe_pointEquiv (r : ι → ℤ) : (pointEquiv b r : E) = point b r := by
  simp only [pointEquiv, Basis.equivFun_symm_apply, Submodule.coe_sum,
    Submodule.coe_smul, Basis.restrictScalars_apply, point, Int.cast_smul_eq_zsmul]

theorem point_surjective : ∀ g : Submodule.span ℤ (Set.range b), ∃ s, point b s = (g : E) := by
  intro g
  exact ⟨(pointEquiv b).symm g, by rw [← coe_pointEquiv, LinearEquiv.apply_symm_apply]⟩

theorem countable_span : Countable (Submodule.span ℤ (Set.range b)) :=
  (pointEquiv b).symm.injective.countable

theorem point_eq_zero (r : ι → ℤ) : point b r = 0 ↔ r = 0 := by
  rw [← coe_pointEquiv, Submodule.coe_eq_zero, map_eq_zero_iff _ (pointEquiv b).injective]

theorem point_mem_span (r : ι → ℤ) : point b r ∈ Submodule.span ℤ (Set.range b) := by
  rw [← coe_pointEquiv]
  exact (pointEquiv b r).property

/-- The fundamental domain uses the interval `[0,1)` on every real coordinate. -/
theorem fundamental_domain [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)) (ZSpan.fundamentalDomain b) ν ∧
      MeasurableSet (ZSpan.fundamentalDomain b) ∧ Bornology.IsBounded (ZSpan.fundamentalDomain b) ∧
      ν (ZSpan.fundamentalDomain b) ≠ ⊤ := by
  haveI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  exact ⟨ZSpan.isAddFundamentalDomain b ν, ZSpan.fundamentalDomain_measurableSet b,
    ZSpan.fundamentalDomain_isBounded b, (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne⟩

/-- Attainment of the shortest squared length in the actual integer coordinates. -/
theorem exists_minimum [Nonempty ι] :
    ∃ r : ι → ℤ, r ≠ 0 ∧ 0 < ‖point b r‖ ^ 2 ∧
      ∀ s, s ≠ 0 → ‖point b r‖ ^ 2 ≤ ‖point b s‖ ^ 2 := by
  haveI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  let i := Classical.arbitrary ι
  let S := (closedBall (0 : E) ‖b i‖ ∩ (Submodule.span ℤ (Set.range b) : Set E)) \ {0}
  have hfinite : S.Finite :=
    (ZSpan.setFinite_inter b isBounded_closedBall).subset (Set.diff_subset)
  have hi : b i ∈ S :=
    ⟨⟨by simp, Submodule.subset_span (Set.mem_range_self i)⟩, b.ne_zero i⟩
  obtain ⟨x, hx, hmin⟩ := hfinite.isCompact.exists_isMinOn ⟨b i, hi⟩ continuous_norm.continuousOn
  obtain ⟨r, hr⟩ := point_surjective b ⟨x, hx.1.2⟩
  change point b r = x at hr
  have hr0 : point b r ≠ 0 := by rw [hr]; exact hx.2
  refine ⟨r, mt (point_eq_zero b r).mpr hr0, pow_pos (norm_pos_iff.mpr hr0) _, ?_⟩
  intro s hs
  rw [hr]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases le_total ‖point b s‖ ‖b i‖ with h|h
  · exact hmin ⟨⟨by simpa using h, point_mem_span b s⟩, mt (point_eq_zero b s).mp hs⟩
  · exact le_trans (hmin hi) h

end

end SedenionicHopf.PolarizedSpan
