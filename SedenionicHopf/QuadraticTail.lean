import SedenionicHopf.QuadraticRemainder
import SedenionicHopf.PolarizedEstimates
import SedenionicHopf.LogDiagonalBound
import SedenionicHopf.ExponentialAbsorption

/-!
# The shortest-shell part of the logarithmic Hessian

Differentiate the diagonal along a real line using its Gaussian
moments. The difference between the Hessians of the diagonal and its
logarithm is quadratic in the exponential scale. The remaining modes
are controlled by the gap to the next lattice shell.
-/

namespace SedenionicHopf.QuadraticTail

open Filter EuclideanWirtinger PolarizedKernel PolarizedMultiplier PolarizedGaussian
open scoped Real InnerProductSpace

noncomputable section

variable {n : ℕ}

private theorem line {v : Source n → ℝ} (hv : ContDiff ℝ 2 v)
    (x u : Source n) {m g : ℝ → ℝ} {a : ℝ}
    (he : ∀ t : ℝ, v (x + (t : ℂ) • u) = m t)
    (hg : ∀ t, HasDerivAt m (g t) t) (ha : HasDerivAt g a 0) :
    v x = m 0 ∧ fderiv ℝ v x u = g 0 ∧ fderiv ℝ (fderiv ℝ v) x u u = a := by
  have hc (t : ℝ) : HasDerivAt (fun s : ℝ => x + (s : ℂ) • u) u t := by
    simpa only [Complex.coe_smul, id_eq, one_smul] using
      ((hasDerivAt_id t).smul_const u).const_add x
  have hf (t : ℝ) : fderiv ℝ v (x + (t : ℂ) • u) u = g t := by
    have h := ((hv.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hc t))
    rw [Function.comp_def, funext he] at h
    exact h.unique (hg t)
  refine ⟨by simpa using he 0, by simpa using hf 0, ?_⟩
  have hd := ((hv.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
    (x + ((0 : ℝ) : ℂ) • u)).hasFDerivAt
  have h := (hd.clm_apply (hasFDerivAt_const u _)).comp_hasDerivAt 0 (hc 0)
  simp only [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
    map_zero, zero_add, add_zero, hf] at h
  simpa using h.unique ha

private theorem log_loss {v a b M A B q e : ℝ} (hv : 1/2 ≤ v) (hq : 0 ≤ q)
    (he : 0 ≤ e) (hqe : q * e ≤ 1) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (h0 : |v - 1| ≤ A * e) (h1 : |a| ≤ B * q * e) (h2 : |b| ≤ M * q ^ 2 * e) :
    |b / v - a ^ 2 / v ^ 2 - b| ≤ (2 * M * A + 4 * B ^ 2) * q * e := by
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hx : |b * (1 - v) / v| ≤ 2 * (M * q ^ 2 * e) * (A * e) := by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos hv', div_le_iff₀ hv']
    refine (mul_le_mul h2 h0 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ 2 * (M * q ^ 2 * e) * (A * e))]
  have hy : |a ^ 2 / v ^ 2| ≤ 4 * (B * q * e) ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos (pow_pos hv' 2), div_le_iff₀ (pow_pos hv' 2)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hv 2)
      (by positivity : 0 ≤ 4 * (B * q * e) ^ 2)]
  rw [show b / v - a ^ 2 / v ^ 2 - b = b * (1 - v) / v - a ^ 2 / v ^ 2 by
    field_simp; ring]
  refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
  calc
    _ = (2 * M * A + 4 * B ^ 2) * q * e * (q * e) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hqe

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : ℝ}

omit [LinearOrder ι] in
private theorem shell_mode (b : Basis ι ℝ (Source n)) (q : ℕ) (c : (ι → ℤ) → ℝ)
    (x u : Source n) (r : ι → ℤ) (hr : ‖point b r‖ ^ 2 = μ) :
    mode (point b) q 2 c (fun j => (⟪point b j, x⟫_ℂ).im)
      (fun j => (⟪point b j, u⟫_ℂ).im) r 0 =
      -(2 * π * (q : ℝ)) ^ 2 * Real.exp (-(π * μ / 2) * (q : ℝ)) * c r *
        Real.cos (2 * π * q * (⟪point b r, x⟫_ℂ).im) * (⟪point b r, u⟫_ℂ).im ^ 2 := by
  rw [mode, hr, show -(π * (q : ℝ) / 2) * μ = -(π * μ / 2) * q by ring]
  simp only [Nat.cast_ofNat, zero_mul, add_zero, show (2 : ℝ) * (π / 2) = π by ring,
    Real.cos_add_pi]
  ring

/-- The second derivative of the log diagonal differs from the sum
of the differentiated shortest modes by O(q exp(-π μ q/2)), uniformly
in the base point and on the closed unit ball of directions. -/
theorem log_second (b : Basis ι ℝ (Source n)) (B : ι → ι → ℤ)
    (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) (hs : ∀ r, r ∈ s ↔ ‖point b r‖ ^ 2 = μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ x u : Source n, ‖u‖ ≤ 1 →
      let v := normalizedDiagonal n q b B
      let e := Real.exp (-(π * μ / 2) * (q : ℝ))
      |fderiv ℝ (fderiv ℝ (fun y => Real.log (v y))) x u u -
        ∑ r ∈ s, (-(2 * π * (q : ℝ)) ^ 2 * e * (chi q B r).re *
          Real.cos (2 * π * q * (⟪point b r, x⟫_ℂ).im) * (⟪point b r, u⟫_ℂ).im ^ 2)| ≤
        C * q * e := by
  let A := tailConst (point b) μ 0
  let D := tailConst (point b) μ 1
  have hA : 0 ≤ A := tailConst_nonneg _ _ _
  obtain ⟨M,hM,hd⟩ := PolarizedEstimates.eventual_estimates B hμ hmin
  obtain ⟨L,hL,hrem⟩ := QuadraticRemainder.remainder b hμ hmin s hs
  have hsmall := ExponentialAbsorption.eventually_pow_mul_exp_le 1 1
    (show 0 < π * μ / 2 by positivity)
  have hgap : ∀ r t, r ≠ t → μ ≤ ‖point b r - point b t‖ ^ 2 := by
    intro r t hrt
    simpa only [sub_eq_add_neg, point_add, point_neg] using hmin (r-t) (sub_ne_zero.mpr hrt)
  have hzero : point b 0 = 0 := by simp [point]
  refine ⟨2 * M * A + 4 * D ^ 2 + L, by positivity, ?_⟩
  filter_upwards [hd,hrem,tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_gt_atTop (0 : ℕ)] with q hv hr hsmall' hq
  intro x u hu v e
  let c (r : ι → ℤ) := (chi q B r).re
  let phase (r : ι → ℤ) := (⟪point b r, x⟫_ℂ).im
  let freq (r : ι → ℤ) := (⟪point b r, u⟫_ℂ).im
  have hc (r) : |c r| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (norm_chi q B r)
  have hf (r) : |freq r| ≤ ‖point b r‖ :=
    (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu))
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hqe : q * e ≤ 1 := by simpa [e] using hsmall'
  have hder := moment_deriv (Real.sqrt_pos.mpr hμ) (separation hμ hgap)
    (zero_lt_one.trans_le hq') hc hf
  obtain ⟨hz,hg,hh⟩ := line hv.1 x u (line_eq_moment n hq B hμ hmin x u)
    (hder 0 phase) (hder 1 phase 0)
  have hbase := moment_le hμ hgap hzero hq' hc (by simp [c, chi, upper]) hf
    (phase := phase) (by simp [phase, hzero])
  have h0 : |v x - 1| ≤ A * e := by
    unfold v
    rw [hz]
    simpa only [A, e, pow_zero, mul_one, if_true,
      show -π * (q : ℝ) * μ / 2 = -(π * μ / 2) * q by ring] using hbase 0 0
  have h1 : |fderiv ℝ v x u| ≤ D * q * e := by
    unfold v
    rw [hg]
    simpa only [D, e, pow_one, one_ne_zero, if_false, sub_zero,
      show -π * (q : ℝ) * μ / 2 = -(π * μ / 2) * q by ring] using hbase 1 0
  have h2 : |fderiv ℝ (fderiv ℝ v) x u u| ≤ M * q ^ 2 * e :=
    (hv.2.2 x u).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hu))
  have hlog := log_loss (hv.2.1 x) (Nat.cast_nonneg q) he hqe hM.le hA h0 h1 h2
  have hne : v x ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hv.2.1 x)).ne'
  rw [LogDiagonalBound.log_second hv.1 hne]
  have hshell := hr c phase freq hc hf
  have hmode : (∑ r ∈ s, mode (point b) q 2 c phase freq r 0) =
      ∑ r ∈ s, (-(2 * π * (q : ℝ)) ^ 2 * e * (chi q B r).re *
          Real.cos (2 * π * q * (⟪point b r, x⟫_ℂ).im) * (⟪point b r, u⟫_ℂ).im ^ 2) :=
    Finset.sum_congr rfl fun r h => shell_mode b q c x u r ((hs r).mp h)
  rw [hmode, ← hh] at hshell
  rw [add_mul, add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hlog hshell)

end
end SedenionicHopf.QuadraticTail
