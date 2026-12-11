import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integration over a rectangular grid

Integrate an inequality on finite samples over the translations of an
anisotropic grid. Only the constant term picks up the area of the cell.
-/

namespace SedenionicHopf.RestrictAverage

open MeasureTheory Set
open scoped ENNReal Function

noncomputable section

/-- Frequency grid with horizontal spacing `k` and vertical spacing `t`. -/
def step (k t : ℝ) : (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun i := ((i.1 : ℝ) * k, (i.2 : ℝ) * t)
  map_zero' := by simp
  map_add' i j := by simp [add_mul]

private def cell (k t : ℝ) := Ico 0 k ×ˢ Ico 0 t

private theorem box_floor {k : ℝ} (hk : 0 < k) (x : ℝ) (i : ℤ) :
    x - (i : ℝ) * k ∈ Ico 0 k ↔ ⌊x/k⌋ = i := by
  rw [mem_Ico, Int.floor_eq_iff, le_div_iff₀ hk, div_lt_iff₀ hk, add_mul, one_mul]
  exact and_congr sub_nonneg (by rw [sub_lt_iff_lt_add, add_comm k])

private theorem tile_mem {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ × ℝ) (i : ℤ × ℤ) :
    x ∈ (step k t i + ·) '' cell k t ↔ (⌊x.1/k⌋, ⌊x.2/t⌋) = i := by
  have h : x ∈ (step k t i + ·) '' cell k t ↔ x - step k t i ∈ cell k t := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun hx => ⟨x - step k t i, hx, add_sub_cancel _ _⟩
  rw [h]
  change (x.1 - (i.1 : ℝ) * k ∈ Ico 0 k ∧ x.2 - (i.2 : ℝ) * t ∈ Ico 0 t) ↔ _
  rw [box_floor hk, box_floor ht, Prod.ext_iff]

private theorem translate (a : ℝ × ℝ) : MeasurePreserving (a + ·) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_add_left _ a

private theorem tile_integral {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (F : ℝ × ℝ → ℝ≥0∞) :
    (∑' i, ∫⁻ y in cell k t, F (step k t i + y)) = ∫⁻ x, F x := by
  let s (i : ℤ × ℤ) := (step k t i + ·) '' cell k t
  have he (i : ℤ × ℤ) : MeasurableEmbedding (step k t i + ·) :=
    (MeasurableEquiv.addLeft _).measurableEmbedding
  have hm (i : ℤ × ℤ) : MeasurableSet (s i) :=
    (he i).measurableSet_image' (measurableSet_Ico.prod measurableSet_Ico)
  have hd : Pairwise (Disjoint on s) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact ((tile_mem hk ht x i).mp hi).symm.trans ((tile_mem hk ht x j).mp hj)
  have hu : (⋃ i, s i) = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_iUnion.mpr ⟨_, (tile_mem hk ht x _).mpr rfl⟩
  have h := lintegral_iUnion (μ := volume) hm hd F
  rw [hu, Measure.restrict_univ] at h
  refine Eq.trans (tsum_congr fun i => ?_) h.symm
  exact ((translate (step k t i)).restrict_image_emb
    (he i) (cell k t)).lintegral_comp_emb (he i) F

/-- The sum over a shifted grid is finite almost everywhere, with integral
over a single cell equal to the full integral on the plane. -/
theorem average {k t : ℝ} {f : ℝ × ℝ → ℝ}
    (hk : 0 < k) (ht : 0 < t) (hf : Integrable f) (hnf : ∀ x, 0 ≤ f x) :
    (∀ᵐ y ∂volume.restrict (Ico 0 k ×ˢ Ico 0 t), Summable fun i => f (step k t i + y)) ∧
    IntegrableOn (fun y => ∑' i, f (step k t i + y)) (Ico 0 k ×ˢ Ico 0 t) ∧
    (∫ y in Ico 0 k ×ˢ Ico 0 t, ∑' i, f (step k t i + y)) = ∫ x, f x := by
  let F (i : ℤ × ℤ) (y : ℝ × ℝ) := ENNReal.ofReal (f (step k t i + y))
  let μ := volume.restrict (cell k t)
  have hm (i : ℤ × ℤ) : AEMeasurable (F i) μ := by
    have h := ((translate (step k t i)).integrable_comp
      hf.aestronglyMeasurable).mpr hf
    exact h.aemeasurable.ennreal_ofReal.restrict
  have hmass : (∫⁻ y, ∑' i, F i y ∂μ) = ENNReal.ofReal (∫ x, f x) := by
    rw [lintegral_tsum hm, ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnf)]
    exact tile_integral hk ht (fun x => ENNReal.ofReal (f x))
  have hfin : (∫⁻ y, ∑' i, F i y ∂μ) ≠ ∞ := hmass ▸ ENNReal.ofReal_ne_top
  have hs := AEMeasurable.ennreal_tsum hm
  have hae := ae_lt_top' hs hfin
  have hs' (y : ℝ × ℝ) : (∑' i, F i y).toReal = ∑' i, f (step k t i + y) := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr (fun _ => ENNReal.toReal_ofReal (hnf _))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with y hy
    have hh := ENNReal.summable_toReal hy.ne
    simpa only [F, ENNReal.toReal_ofReal (hnf _)] using hh
  · simp_rw [← hs']
    exact integrable_toReal_of_lintegral_ne_top hs hfin
  · simp_rw [← hs']
    exact (integral_toReal hs hae).trans (by rw [hmass, ENNReal.toReal_ofReal (integral_nonneg hnf)])

/-- Integrate a uniform finite-sample bound, leaving the exterior integral
with its original coefficient. -/
theorem transfer {k t C D : ℝ} {f g : ℝ × ℝ → ℝ}
    (hk : 0 < k) (ht : 0 < t) (hf : Integrable f) (hg : Integrable g)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (hs : ∀ y : ℝ × ℝ, (Summable fun i => g (step k t i + y)) →
      ∀ s : Finset (ℤ × ℤ), ∑ i ∈ s, f (step k t i + y) ≤ C + D * ∑' i, g (step k t i + y)) :
    (∫ x, f x) ≤ k * t * C + D * (∫ x, g x) := by
  obtain ⟨hsf, hif, hef⟩ := average hk ht hf hnf
  obtain ⟨hsg, hig, heg⟩ := average hk ht hg hng
  have hvol : volume.real (Ico 0 k ×ˢ Ico 0 t) = k * t := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ico_of_le hk.le,
      Real.volume_real_Ico_of_le ht.le, sub_zero, sub_zero]
  have hc : IntegrableOn (fun _ => C) (Ico 0 k ×ˢ Ico 0 t) := by
    apply integrableOn_const.mpr
    right
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h := hig.const_mul D
  rw [← hef, ← heg, ← hvol, ← smul_eq_mul, ← setIntegral_const,
    ← integral_const_mul, ← integral_add hc h]
  apply integral_mono_ae hif (hc.add h)
  filter_upwards [hsf, hsg] with y hfy hgy
  exact le_of_tendsto hfy.hasSum (Filter.Eventually.of_forall (hs y hgy))

end
end SedenionicHopf.RestrictAverage
