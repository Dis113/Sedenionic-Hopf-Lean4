import SedenionicHopf.PeriodicPotential

/-!
# A radial integral for plurisubharmonic potentials

Differentiate the weighted radial first derivative on a fixed unit ball.
The integral of an angular derivative vanishes by rotation invariance.
Adding that zero converts the second derivative on a real ray into the
Laplacian on its complex line. Only two real derivatives are needed.
-/

namespace SedenionicHopf.RadialMean

open MeasureTheory Metric Set Filter Complex EuclideanWirtinger PeriodicPotential
open scoped Topology Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

private theorem on_ball {F D : ℝ → Source n → ℝ} {t : ℝ}
    (hf : ContinuousOn (Function.uncurry F)
      (closedBall t (1/4) ×ˢ closedBall (0 : Source n) 1))
    (hd : ContinuousOn (Function.uncurry D)
      (closedBall t (1/4) ×ˢ closedBall (0 : Source n) 1))
    (h : ∀ s ∈ closedBall t (1/4), ∀ y ∈ closedBall (0 : Source n) 1,
      HasDerivAt (fun a => F a y) (D s y) s) :
    IntegrableOn (D t) (closedBall (0 : Source n) 1) ∧
    HasDerivAt (fun a => ∫ y in closedBall (0 : Source n) 1, F a y)
      (∫ y in closedBall (0 : Source n) 1, D t y) t := by
  have hp : (0 : ℝ) < 1/4 := by norm_num
  have ht := mem_closedBall_self (x := t) hp.le
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (1/4)).prod
    (isCompact_closedBall (0 : Source n) 1)).exists_bound_of_continuousOn hd
  have hc (s) (hs : s ∈ closedBall t (1/4)) :
      ContinuousOn (F s) (closedBall (0 : Source n) 1) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hs, hy⟩)
  have hd' : ContinuousOn (D t) (closedBall (0 : Source n) 1) :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) hp _ ((hc t ht).integrableOn_compact (isCompact_closedBall _ _))
    (hd'.aestronglyMeasurable measurableSet_closedBall) _
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top))
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact fun s hs => h s (ball_subset_closedBall hs) y hy
  · filter_upwards [closedBall_mem_nhds t hp] with s hs
    exact (hc s hs).aestronglyMeasurable measurableSet_closedBall
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact fun s hs => hC (s,y) ⟨ball_subset_closedBall hs,hy⟩

private def rotation (n : ℕ) (s : ℝ) : Source n ≃ₗᵢ[ℝ] Source n where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ (Source n) (circleMap 0 1 s)
    (norm_ne_zero_iff.mp (by simp [norm_circleMap_zero]))).restrictScalars ℝ
  norm_map' y := by
    change ‖circleMap 0 1 s • y‖ = ‖y‖
    simp [norm_smul, norm_circleMap_zero]

private theorem rotate_integral (g : Source n → ℝ) (s : ℝ) :
    (∫ y in closedBall (0 : Source n) 1, g (circleMap 0 1 s • y)) =
      ∫ y in closedBall (0 : Source n) 1, g y := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← (rotation n s).measurePreserving.integral_comp
      (rotation n s).toHomeomorph.measurableEmbedding ((closedBall (0 : Source n) 1).indicator g)]
  apply integral_congr_ae
  filter_upwards with y
  have he : rotation n s y ∈ closedBall (0 : Source n) 1 ↔
      y ∈ closedBall (0 : Source n) 1 := by simp [mem_closedBall]
  by_cases hy : y ∈ closedBall (0 : Source n) 1
  · rw [indicator_of_mem hy, indicator_of_mem (he.mpr hy)]
    rfl
  · rw [indicator_of_not_mem hy, indicator_of_not_mem (mt he.mp hy)]

variable {v : Source n → ℝ} {t : ℝ}

private theorem angular (hv : ContDiffOn ℝ 2 v (ball (0 : Source n) 1.5))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let D := fun y : Source n => (1 - ‖y‖ ^ 2) *
      (t * fderiv ℝ (fderiv ℝ v) (t • y) (I • y) (I • y) - fderiv ℝ v (t • y) y)
    IntegrableOn D (closedBall (0 : Source n) 1) ∧
    (∫ y in closedBall (0 : Source n) 1, D y) = 0 := by
  let r (s : ℝ) (y : Source n) := circleMap 0 1 s • y
  have dr (s : ℝ) (y : Source n) : HasDerivAt (fun a => r a y) (I • r s y) s := by
    simpa only [r, smul_smul, mul_comm I] using (hasDerivAt_circleMap 0 1 s).smul_const y
  have hr (s : ℝ) (y : Source n) : ‖r s y‖ = ‖y‖ := (rotation n s).norm_map y
  have hm (s : ℝ) (y : Source n) (hy : y ∈ closedBall (0 : Source n) 1) :
      t • r s y ∈ ball (0 : Source n) 1.5 := by
    rw [mem_ball_zero_iff, norm_smul, hr, Real.norm_of_nonneg ht.1]
    rw [mem_closedBall, dist_zero_right] at hy
    nlinarith [ht.1, ht.2]
  let g (y : Source n) := (1 - ‖y‖ ^ 2) * fderiv ℝ v (t • y) (I • y)
  let k (y : Source n) := (1 - ‖y‖ ^ 2) *
    (t * fderiv ℝ (fderiv ℝ v) (t • y) (I • y) (I • y) - fderiv ℝ v (t • y) y)
  let S := closedBall (0 : ℝ) (1/4) ×ˢ closedBall (0 : Source n) 1
  have hc : ContinuousOn (Function.uncurry r) S :=
    (((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd).continuousOn
  have hs := hv.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)
  have h1 : ContinuousOn (fun p : ℝ × Source n => fderiv ℝ v (t • r p.1 p.2)) S :=
    hs.continuousOn.comp (hc.const_smul t) (fun p hp => hm _ _ hp.2)
  have h2 : ContinuousOn (fun p : ℝ × Source n => fderiv ℝ (fderiv ℝ v) (t • r p.1 p.2)) S :=
    (hs.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp (hc.const_smul t)
      (fun p hp => hm _ _ hp.2)
  have hh := on_ball (F := fun s y => g (r s y)) (D := fun s y => k (r s y)) (t := 0)
    ((continuousOn_const.sub (hc.norm.pow 2)).mul (h1.clm_apply (hc.const_smul I)))
    ((continuousOn_const.sub (hc.norm.pow 2)).mul
      ((continuousOn_const.mul ((h2.clm_apply (hc.const_smul I)).clm_apply (hc.const_smul I))).sub
      (h1.clm_apply hc)))
    (by
      intro s _ y hy
      have hd := (hs.differentiableOn le_rfl |>.differentiableAt
        (isOpen_ball.mem_nhds (hm s y hy))).hasFDerivAt.comp_hasDerivAt s ((dr s y).const_smul t)
      have he := (hd.clm_apply ((dr s y).const_smul I)).const_mul (1 - ‖y‖ ^ 2)
      simp only [g, k, hr]
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
        smul_smul I I, I_mul_I, neg_smul, one_smul, map_neg, sub_eq_add_neg] using he)
  have hconst : (fun s => ∫ y in closedBall (0 : Source n) 1, g (r s y)) =
      fun _ : ℝ => ∫ y in closedBall (0 : Source n) 1, g y := funext (rotate_integral g)
  rw [hconst] at hh
  have he := hh.2.unique (hasDerivAt_const (0 : ℝ) _)
  have he0 (y : Source n) : r 0 y = y := by simp [r, circleMap_zero]
  simpa only [he0, k] using And.intro hh.1 he

/-- The radial flux against the derivative of the polynomial weight. -/
def flux (v : Source n → ℝ) (t : ℝ) : ℝ :=
  ∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) * (t * fderiv ℝ v (t • y) y)

theorem flux_derivative (hv : ContDiffOn ℝ 2 v (ball (0 : Source n) 1.5))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (flux v)
      (∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) * (t * lineTrace v y (t • y))) t := by
  let S := closedBall t (1/4) ×ˢ closedBall (0 : Source n) 1
  have hm : MapsTo (fun p : ℝ × Source n => p.1 • p.2) S (ball (0 : Source n) 1.5) := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hs
    rw [mem_closedBall, dist_zero_right] at hy
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hy)
    rw [abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hs := hv.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)
  have h1 := hs.continuousOn.comp (continuous_fst.smul continuous_snd).continuousOn hm
  have h2 := (hs.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp
    (continuous_fst.smul continuous_snd).continuousOn hm
  let D := fun (s : ℝ) (y : Source n) => (1 - ‖y‖ ^ 2) *
    (fderiv ℝ v (s • y) y + s * fderiv ℝ (fderiv ℝ v) (s • y) y y)
  have hh := on_ball (F := fun (s : ℝ) (y : Source n) =>
      (1 - ‖y‖ ^ 2) * (s * fderiv ℝ v (s • y) y)) (D := D) (t := t)
    ((continuousOn_const.sub (continuous_snd.continuousOn.norm.pow 2)).mul
      (continuous_fst.continuousOn.mul (h1.clm_apply continuous_snd.continuousOn)))
    ((continuousOn_const.sub (continuous_snd.continuousOn.norm.pow 2)).mul
      ((h1.clm_apply continuous_snd.continuousOn).add (continuous_fst.continuousOn.mul
      ((h2.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn))))
    (by
      intro s hst y hy
      have hd := (hs.differentiableOn le_rfl |>.differentiableAt
        (isOpen_ball.mem_nhds (hm (show (s,y) ∈ S from ⟨hst,hy⟩)))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const y)
      simpa only [Function.comp_def, D, id_eq, one_smul, one_mul, map_zero, add_zero] using
        ((hasDerivAt_id s).mul (hd.clm_apply (hasDerivAt_const s y))).const_mul (1 - ‖y‖ ^ 2))
  obtain ⟨hi, he⟩ := angular hv ht
  have heq : (∫ y in closedBall (0 : Source n) 1,
      (1 - ‖y‖ ^ 2) * (t * lineTrace v y (t • y))) =
      ∫ y in closedBall (0 : Source n) 1, D t y := by
    conv_rhs => rw [← add_zero (∫ y in closedBall (0 : Source n) 1, D t y), ← he]
    rw [← integral_add hh.1 hi]
    apply integral_congr_ae
    filter_upwards with y
    unfold lineTrace D
    ring
  rw [heq]
  exact hh.2

/-- Monotonicity uses only positivity of the actual line Laplacians. -/
theorem flux_mono (hv : ContDiffOn ℝ 2 v (ball (0 : Source n) 1.5))
    (hp : ∀ x ∈ ball (0 : Source n) 1.5, ∀ u, 0 ≤ lineTrace v u x) :
    MonotoneOn (flux v) (Icc (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun s hs => (flux_derivative hv hs).continuousAt.continuousWithinAt)
    (fun s hs => (flux_derivative hv (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have ht := interior_subset hs
  rw [(flux_derivative hv ht).deriv]
  apply setIntegral_nonneg measurableSet_closedBall
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  have hm : s • y ∈ ball (0 : Source n) 1.5 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2]
  exact mul_nonneg (by nlinarith [norm_nonneg y]) (mul_nonneg ht.1 (hp _ hm _))

end
end SedenionicHopf.RadialMean
