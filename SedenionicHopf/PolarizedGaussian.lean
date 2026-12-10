import SedenionicHopf.GaussianLinearSource
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Gaussian estimates for separated lattice frequencies in Proposition 20.6

A disjoint-ball comparison gives absolute convergence for any uniformly
separated family in a finite-dimensional Euclidean space. Keeping one unit
of Gaussian decay for summability leaves the sharp minimum in the exponent.
-/

namespace SedenionicHopf.PolarizedGaussian

open MeasureTheory Metric Real Filter
open scoped Topology

noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V]
  {f : ι → V} {δ a : ℝ}

private theorem compare_ball (ha : 0 < a) (j : ℕ) {r : ℝ}
    (x y : V) (hy : y ∈ ball x r) :
    ‖x‖ ^ j * exp (-a * ‖x‖ ^ 2) ≤
      exp (j * r + a * r ^ 2) * exp (-(a / 2) * ‖y‖ ^ 2 + j * ‖y‖) := by
  have hxy : ‖x‖ ≤ ‖y‖ + r := by
    have h := (mem_ball.mp hy).le
    rw [dist_comm, dist_eq_norm] at h
    linarith [norm_sub_norm_le x y]
  have hyx : ‖y‖ ≤ ‖x‖ + r := by
    have h := (mem_ball.mp hy).le
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le y x]
  have hy2 : ‖y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + r ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hyx 2, sq_nonneg (‖x‖ - r)]
  have hpow : ‖x‖ ^ j ≤ exp (j * ‖x‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [Real.add_one_le_exp ‖x‖]) _
  refine (mul_le_mul_of_nonneg_right hpow (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
    mul_le_mul_of_nonneg_left hy2 ha.le]

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Absolute summability with an arbitrary polynomial weight. No covolume
normalization or full-rank assumption is necessary. -/
theorem summable_weight (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ dist (f i) (f j))
    (ha : 0 < a) (j : ℕ) :
    Summable (fun i ↦ ‖f i‖ ^ j * exp (-a * ‖f i‖ ^ 2)) := by
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let g : V → ℝ := fun y ↦ exp (j * r + a * r ^ 2) * exp (-(a / 2) * ‖y‖ ^ 2 + j * ‖y‖)
  have hg : Integrable g :=
    (GaussianLinearSource.integrable_exp_neg_sq_add_norm (half_pos ha) j).const_mul _
  have hV : 0 < volume.real (ball (0 : V) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : V) hr).ne' measure_ball_lt_top.ne
  refine summable_of_sum_le (c := (∫ y, g y) / volume.real (ball (0 : V) r))
    (fun i ↦ by dsimp; positivity) (fun s ↦ ?_)
  rw [le_div_iff₀ hV, mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ∫ y in ball (f i) r, g y := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [← Measure.addHaar_real_ball_center volume (f i) r, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_ball_lt_top))
        hg.integrableOn measurableSet_ball (compare_ball ha j (f i))
    _ = ∫ y in ⋃ i ∈ s, ball (f i) r, g y := by
      refine (integral_finset_biUnion s (s := fun i ↦ ball (f i) r)
        (fun _ _ ↦ measurableSet_ball) ?_ (fun _ _ ↦ hg.integrableOn)).symm
      intro i _ k _ hik
      refine Set.disjoint_left.mpr (fun y hi hk ↦ ?_)
      have hi' := mem_ball.mp hi
      have hk' := mem_ball.mp hk
      rw [dist_comm] at hi'
      unfold r at hi' hk'
      linarith [hsep i k hik, dist_triangle (f i) y (f k)]
    _ ≤ _ := setIntegral_le_integral hg (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)

/-- Translated Gaussian convergence, as required for the off-diagonal kernel. -/
theorem summable_shift (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ dist (f i) (f j))
    (ha : 0 < a) (z : V) :
    Summable (fun i ↦ exp (-a * ‖z - f i‖ ^ 2)) := by
  have hsep' : ∀ i j, i ≠ j → δ ≤ dist (z - f i) (z - f j) := by
    intro i j hij
    simpa only [dist_sub_left] using hsep i j hij
  simpa only [pow_zero, one_mul] using
    summable_weight (f := fun i ↦ z - f i) hδ hsep' ha 0

variable {q μ : ℝ} {c phase freq : ι → ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem separation (_hμ : 0 < μ) (hmin : ∀ i k, i ≠ k → μ ≤ ‖f i - f k‖ ^ 2) :
    ∀ i k, i ≠ k → Real.sqrt μ ≤ dist (f i) (f k) := by
  intro i k hik
  rw [dist_eq_norm]
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hmin i k hik⟩)

/-- A mode on a real line with initial phase `phase` and signed frequency
`freq`, differentiated `j` times in the line parameter. -/
def mode (f : ι → V) (q : ℝ) (j : ℕ) (c phase freq : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  c i * exp (-(π * q / 2) * ‖f i‖ ^ 2) * (2 * π * q * freq i) ^ j *
    cos (2 * π * q * (phase i + t * freq i) + j * (π / 2))

def moment (f : ι → V) (q : ℝ) (j : ℕ) (c phase freq : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, mode f q j c phase freq i t

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem norm_mode_le (hq : 0 < q) (hc : ∀ i, |c i| ≤ 1)
    (hf : ∀ i, |freq i| ≤ ‖f i‖) (j : ℕ) (phase : ι → ℝ) (i : ι) (t : ℝ) :
    ‖mode f q j c phase freq i t‖ ≤
      (2 * π * q) ^ j * (‖f i‖ ^ j * exp (-(π * q / 2) * ‖f i‖ ^ 2)) := by
  simp only [Real.norm_eq_abs, mode, abs_mul, abs_pow, abs_of_pos (exp_pos _),
    abs_of_pos pi_pos, abs_of_pos hq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  calc
    _ ≤ 1 * exp (-(π * q / 2) * ‖f i‖ ^ 2) * (2 * π * q * ‖f i‖) ^ j := by
      gcongr
      · exact hc i
      · exact hf i
    _ = _ := by rw [mul_pow]; ring

theorem summable_mode (hδ : 0 < δ) (hsep : ∀ i k, i ≠ k → δ ≤ dist (f i) (f k))
    (hq : 0 < q) (hc : ∀ i, |c i| ≤ 1) (hf : ∀ i, |freq i| ≤ ‖f i‖)
    (j : ℕ) (phase : ι → ℝ) (t : ℝ) :
    Summable (fun i ↦ mode f q j c phase freq i t) :=
  ((summable_weight hδ hsep (show 0 < π * q / 2 by positivity) j).mul_left
    ((2 * π * q) ^ j)).of_norm_bounded _ (fun i ↦ norm_mode_le hq hc hf j phase i t)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem mode_deriv (f : ι → V) (q : ℝ) (j : ℕ) (c phase freq : ι → ℝ)
    (i : ι) (t : ℝ) :
    HasDerivAt (mode f q j c phase freq i) (mode f q (j + 1) c phase freq i t) t := by
  have h := (((((hasDerivAt_id' t).mul_const (freq i)).const_add (phase i)).const_mul
    (2 * π * q)).add_const (j * (π / 2))).cos.const_mul
      (c i * exp (-(π * q / 2) * ‖f i‖ ^ 2) * (2 * π * q * freq i) ^ j)
  convert h using 1
  simp only [mode, Nat.cast_add, Nat.cast_one, pow_succ, one_mul]
  rw [show 2 * π * q * (phase i + t * freq i) + ((j : ℝ) + 1) * (π / 2) =
    2 * π * q * (phase i + t * freq i) + j * (π / 2) + π / 2 by ring,
    cos_add_pi_div_two]
  ring

/-- Successive moments are actual derivatives in the line parameter. -/
theorem moment_deriv (hδ : 0 < δ) (hsep : ∀ i k, i ≠ k → δ ≤ dist (f i) (f k))
    (hq : 0 < q) (hc : ∀ i, |c i| ≤ 1) (hf : ∀ i, |freq i| ≤ ‖f i‖)
    (j : ℕ) (phase : ι → ℝ) (t : ℝ) :
    HasDerivAt (moment f q j c phase freq) (moment f q (j + 1) c phase freq t) t :=
  hasDerivAt_tsum (g := mode f q j c phase freq) (g' := mode f q (j + 1) c phase freq)
    ((summable_weight hδ hsep (show 0 < π * q / 2 by positivity) (j + 1)).mul_left
      ((2 * π * q) ^ (j + 1)))
    (mode_deriv f q j c phase freq) (norm_mode_le hq hc hf (j + 1) phase)
    (summable_mode hδ hsep hq hc hf j phase t) t

/-- A constant independent of the scale, the initial phases, and the direction. -/
def tailConst (f : ι → V) (μ : ℝ) (j : ℕ) : ℝ :=
  (2 * π) ^ j * exp (π * μ / 2) * ∑' i, ‖f i‖ ^ j * exp (-(π / 2) * ‖f i‖ ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem tailConst_nonneg (f : ι → V) (μ : ℝ) (j : ℕ) : 0 ≤ tailConst f μ j := by
  unfold tailConst
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ ↦ by positivity))

private theorem scale_bound {s : ℝ} (hs : μ ≤ s) (hq : 1 ≤ q) :
    exp (-(π * q / 2) * s) ≤ exp (-(π / 2) * s) *
      (exp (π * μ / 2) * exp (-π * q * μ / 2)) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hq)) (sub_nonneg.mpr hs)]

variable [Zero ι]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem mode_zero (h0 : f 0 = 0) (hc0 : c 0 = 1)
    (hf : ∀ i, |freq i| ≤ ‖f i‖) (hp0 : phase 0 = 0) (q : ℝ) (j : ℕ) (t : ℝ) :
    mode f q j c phase freq 0 t = if j = 0 then 1 else 0 := by
  have hf0 : freq 0 = 0 := abs_nonpos_iff.mp (by simpa [h0] using hf 0)
  by_cases hj : j = 0 <;> simp [mode, h0, hc0, hf0, hp0, hj]

/-- The sharp exponential bound for the deviation and every directional
derivative, uniform over the real line and all choices of phases. -/
theorem moment_le (hμ : 0 < μ) (hmin : ∀ i k, i ≠ k → μ ≤ ‖f i - f k‖ ^ 2)
    (h0 : f 0 = 0) (hq : 1 ≤ q) (hc : ∀ i, |c i| ≤ 1) (hc0 : c 0 = 1)
    (hf : ∀ i, |freq i| ≤ ‖f i‖) (hp0 : phase 0 = 0) (j : ℕ) (t : ℝ) :
    |moment f q j c phase freq t - (if j = 0 then 1 else 0)| ≤
      tailConst f μ j * q ^ j * exp (-π * q * μ / 2) := by
  classical
  have hq0 := zero_lt_one.trans_le hq
  have hsep := separation hμ hmin
  have hδ := Real.sqrt_pos.mpr hμ
  have hsum := summable_mode hδ hsep hq0 hc hf j phase t
  let M := (2 * π) ^ j * exp (π * μ / 2) * q ^ j * exp (-π * q * μ / 2)
  let w := fun i ↦ ‖f i‖ ^ j * exp (-(π / 2) * ‖f i‖ ^ 2)
  let g := fun i ↦ if i = 0 then 0 else mode f q j c phase freq i t
  have hw : Summable w := summable_weight hδ hsep (half_pos pi_pos) j
  have hle (i : ι) : ‖g i‖ ≤ M * w i := by
    by_cases hi : i = 0
    · simp only [g, if_pos hi, norm_zero]
      unfold M w
      positivity
    simp only [g, if_neg hi]
    have hs : μ ≤ ‖f i‖ ^ 2 := by simpa [h0] using hmin i 0 hi
    refine (norm_mode_le hq0 hc hf j phase i t).trans ?_
    calc
      _ ≤ (2 * π * q) ^ j * (‖f i‖ ^ j * (exp (-(π / 2) * ‖f i‖ ^ 2) *
          (exp (π * μ / 2) * exp (-π * q * μ / 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (scale_bound hs hq) (by positivity)) (by positivity)
      _ = _ := by unfold M w; rw [mul_pow]; ring
  have hg := (hw.mul_left M).of_nonneg_of_le (fun i ↦ norm_nonneg (g i)) hle
  rw [moment, hsum.tsum_eq_add_tsum_ite 0, mode_zero h0 hc0 hf hp0, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hg).trans
    ((hg.tsum_le_tsum hle (hw.mul_left M)).trans ?_)
  rw [tsum_mul_left, tailConst]
  unfold M w
  exact le_of_eq (by ring)

/-- Positivity for all sufficiently large real scales, uniformly in the data. -/
theorem eventually_half (hμ : 0 < μ) (hmin : ∀ i k, i ≠ k → μ ≤ ‖f i - f k‖ ^ 2)
    (h0 : f 0 = 0) :
    ∀ᶠ q : ℝ in atTop, ∀ c phase freq : ι → ℝ, (∀ i, |c i| ≤ 1) → c 0 = 1 →
      (∀ i, |freq i| ≤ ‖f i‖) → phase 0 = 0 →
      ∀ t, 1 / 2 ≤ moment f q 0 c phase freq t := by
  have he : Tendsto (fun q : ℝ ↦ exp (-π * q * μ / 2)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < π * μ / 2 by positivity))).congr (fun q ↦ ?_)
    simp only [Function.comp_apply, id_eq]
    congr 1
    ring
  have hC : Tendsto (fun q : ℝ ↦ tailConst f μ 0 * exp (-π * q * μ / 2)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using he.const_mul (tailConst f μ 0)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hC.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with q hq heq
  intro c phase freq hc hc0 hf hp0 t
  have h := moment_le hμ hmin h0 hq hc hc0 hf hp0 0 t
  simp only [if_true, pow_zero, mul_one] at h
  linarith only [(abs_le.mp h).1, heq]

end

end SedenionicHopf.PolarizedGaussian
