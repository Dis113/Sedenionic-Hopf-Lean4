import SedenionicHopf.PeriodicPotential
import SedenionicHopf.SharpRateReduction

/-!
# Normalization of periodic competitors for Propositions 20.6 and 20.7

Here the metric bound is on the unscaled lift. We rescale the actual map,
compute its translated-ball energy limit, and pad the target. The last
theorem spells out which analytic lattice input is needed for the lower rate.
-/

namespace SedenionicHopf.PeriodicCapacity

open Set Filter EuclideanWirtinger UniformProjectiveChart ProjectiveCapacity
  PeriodicPotential DirectionalFubiniStudy ExponentialAbsorption
open scoped Topology Real

noncomputable section

variable {n d D : ℕ} {F : Source n → Source d} {q L : ℝ}

theorem metric_dilate (hF : Differentiable ℂ F) (s : ℝ) (x u : Source n) :
    directionalMetric (fun y => F (s • y)) x u = s ^ 2 * directionalMetric F (s • x) u := by
  have hd := (hF (s • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℂ) (E := Source n) x).const_smul s)
  unfold directionalMetric
  simp only [id_eq, Function.comp_def] at hd
  rw [hd.fderiv]
  have he (v : Source n) : fderiv ℂ F (s • x) (s • v) = s • fderiv ℂ F (s • x) v :=
    ((fderiv ℂ F (s • x)).restrictScalars ℝ).map_smul s v
  have hi (v w : Source d) : @inner ℂ _ _ v (s • w) = s • @inner ℂ _ _ v w :=
    ((innerSL ℂ v).restrictScalars ℝ).map_smul s w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, he, hi,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem cell_dilate (hc : HasCompactCell (error q F)) {s : ℝ} (hs : s ≠ 0) :
    HasCompactCell (error (s ^ 2 * q) (fun y => F (s • y))) := by
  have he (x : Source n) :
      error (s ^ 2 * q) (fun y => F (s • y)) x = error q F (s • x) := by
    simp only [error, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  obtain ⟨K, hK, h⟩ := hc
  refine ⟨(fun x => s⁻¹ • x) '' K, hK.image (by fun_prop), fun x => ?_⟩
  obtain ⟨y, hy, ht⟩ := h (s • x)
  refine ⟨s⁻¹ • y, ⟨y, hy, rfl⟩, fun z => ?_⟩
  rw [he, he, smul_add, smul_add, smul_inv_smul₀ hs, ht]

variable [NeZero n]

theorem limit_le_capacity {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasContractiveMetricAt f x) {b : ℝ}
    (hm : Tendsto (maximalAverage f) atTop (𝓝 b)) : b ≤ capacity n d := by
  let M := {p : Source n → Projectivization ℂ (Source d) // ∀ x, HasContractiveMetricAt p x}
  have hb : BddAbove (range (fun p : M => limsup (maximalAverage p.val) atTop)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    simpa using limsup_maximalAverage_le p.property (δ := 0) (L := 1) zero_lt_one
      (fun _ => div_nonneg (MeasureTheory.integral_nonneg
        (fun y => ProjectiveMetric.projectiveDeficit_nonneg (p.property y)))
        MeasureTheory.measureReal_nonneg)
  rw [← hm.limsup_eq]
  exact le_ciSup hb (⟨f, hf⟩ : M)

theorem normalized_competitor (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0)
    (hc : HasCompactCell (error q F)) (hL : 0 < L)
    (hm : ∀ x u, directionalMetric F x u ≤ L * ‖u‖ ^ 2) :
    let s := (√L)⁻¹
    let f := project (fun x => F (s • x)) (fun x => h0 (s • x))
    (∀ x, HasContractiveMetricAt f x) ∧ Tendsto (maximalAverage f) atTop (𝓝 (q / L)) := by
  let s := (√L)⁻¹
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have hsq : s ^ 2 = L⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hL.le]
  have hd : Differentiable ℂ (fun y => F (s • y)) :=
    hF.comp (differentiable_id.const_smul s)
  constructor
  · intro x
    refine ⟨univ, isOpen_univ, mem_univ x, _, hd.differentiableOn, fun y _ => h0 _,
      fun y _ => rfl, fun u => ?_⟩
    rw [metric_dilate hF, hsq]
    exact (inv_mul_le_iff₀ hL).mpr (hm _ _)
  · rw [show q / L = s ^ 2 * q by rw [hsq, div_eq_inv_mul]]
    exact mean_limit hd (fun _ => h0 _) (cell_dilate hc hs)

theorem capacity_lower (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0)
    (hc : HasCompactCell (error q F)) (hL : 0 < L)
    (hm : ∀ x u, directionalMetric F x u ≤ L * ‖u‖ ^ 2) (hd : d ≤ D) :
    q / L ≤ capacity n D := by
  obtain ⟨hf, ht⟩ := normalized_competitor hF h0 hc hL hm
  exact (limit_le_capacity hf ht).trans (CapacityMonotone.capacity_mono n hd)

/-- The remaining input to the lattice lower bound is about sections,
their dimension and a pointwise metric estimate only. -/
def LatticeSections (n : ℕ) (B C : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∃ F : Source n → Source (q ^ n),
    Differentiable ℂ F ∧ (∀ x, F x ≠ 0) ∧ HasCompactCell (error q F) ∧
      ∀ x u, directionalMetric F x u ≤
        ((q : ℝ) + C * q ^ 2 * Real.exp (-B * q)) * ‖u‖ ^ 2

theorem gap_of_sections {B C : ℝ} (hC : 0 < C) (h : LatticeSections n B C) :
    ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-B * q) := by
  have ht := (tendsto_nat_floor_atTop.comp
    (tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))))
  filter_upwards [ht.eventually h, ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with D hD hq hDpos
  let q := ⌊dimensionScale n D⌋₊
  have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hdim : q ^ n ≤ D := by
    have he : dimensionScale n D ^ n = (D : ℝ) := by
      rw [dimensionScale, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (NeZero.ne n)]
    have hle := pow_le_pow_left₀ (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
      (Nat.floor_le (dimensionScale_pos n hDpos).le) n
    rw [he] at hle
    exact_mod_cast hle
  obtain ⟨F, hF, h0, hc, hm⟩ := hD
  let a := C * q * Real.exp (-B * q)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < (q : ℝ) + C * q ^ 2 * Real.exp (-B * q) := by positivity
  have hl := capacity_lower hF h0 hc hL hm hdim
  change 1 - capacity n D ≤ a
  apply (sub_le_sub_left hl 1).trans
  change 1 - (q : ℝ) / (q + C * q ^ 2 * Real.exp (-B * q)) ≤ a
  rw [show (q : ℝ) + C * q ^ 2 * Real.exp (-B * q) = q * (1 + a) by dsimp [a]; ring,
    div_mul_eq_div_div, div_self hp.ne']
  rw [sub_le_comm, le_div_iff₀ (by positivity : 0 < 1 + a)]
  nlinarith [sq_nonneg a]

theorem rate_of_sections {B C : ℝ} (hC : 0 < C) (h : LatticeSections n B C) :
    B ≤ liminf (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop :=
  SharpRateReduction.liminf_of_lattice_bound hC (gap_of_sections hC h)

end
end SedenionicHopf.PeriodicCapacity
