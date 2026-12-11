import SedenionicHopf.WindowDerivatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth shell cutoff for equation dual33

On the scale 1/R around a frequency x, the change in the shell coordinate
is quadratic with bounded coefficients. Factoring out half the exponential
decay also bounds the coefficients of the quadratic prefactor. This reduces
every derivative estimate to a compact set of parameters.
-/

namespace SedenionicHopf.DualCutoff

open Metric EuclideanWirtinger Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {n : ℕ} {R lam : ℝ}

/-- A smooth extension of the positive-side polynomial times exponential. -/
def chi (u : ℝ) : ℝ :=
  (1 + u ^ 2) * Real.exp (-u) * Real.smoothTransition (1 + u)

theorem smooth : ContDiff ℝ ∞ chi :=
  ((contDiff_const.add (contDiff_id.pow 2)).mul (Real.contDiff_exp.comp contDiff_id.neg)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem nonneg (u : ℝ) : 0 ≤ chi u :=
  mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

theorem le_neg_one {u : ℝ} (h : u ≤ -1) : chi u = 0 := by
  rw [chi, Real.smoothTransition.zero_of_nonpos (by linarith : 1 + u ≤ 0), mul_zero]

theorem eq_nonneg {u : ℝ} (h : 0 ≤ u) : chi u = (1 + u ^ 2) * Real.exp (-u) := by
  rw [chi, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + u), mul_one]

private theorem norm_lt (hR : 1 ≤ R) (hl : 1 ≤ lam) (hl' : lam ≤ 2) (x : Source n)
    (h : -1 ≤ R ^ 2 - ‖x‖ ^ 2 / lam ^ 2) : ‖x‖ < 3 * R := by
  have h₁ := zero_lt_one.trans_le hR
  have h₂ := zero_lt_one.trans_le hl
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ ≤ (R ^ 2 + 1) * lam ^ 2 := (div_le_iff₀ (by positivity : 0 < lam ^ 2)).mp (by linarith)
    _ ≤ (R ^ 2 + 1) * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le hl' _) (by positivity)
    _ < _ := by nlinarith

theorem supported (hR : 1 ≤ R) (hl : 1 ≤ lam) (hl' : lam ≤ 2)
    {x : Source n} (hx : 3 * R ≤ ‖x‖) :
    chi (R ^ 2 - ‖x‖ ^ 2 / lam ^ 2) = 0 :=
  le_neg_one (le_of_not_ge (fun h => not_le_of_gt (norm_lt hR hl hl' x h) hx))

/-- After the exponential factor has been extracted, the two coefficients
in the square are d and u*d. Both remain bounded on the entire half-line. -/
private def d (u : ℝ) : ℝ := Real.exp (-u / 2 + |u| / 4)

private theorem coeff {u : ℝ} (hu : -1 ≤ u) :
    ‖d u‖ ≤ 4 + Real.exp 1 ∧ ‖u * d u‖ ≤ 4 + Real.exp 1 := by
  have hd : 0 < d u := Real.exp_pos _
  have he : d u ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  rw [norm_mul, Real.norm_eq_abs u, Real.norm_of_nonneg hd.le]
  refine ⟨by linarith, ?_⟩
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h, d, abs_of_nonneg h,
      show -u / 2 + u / 4 = -(u / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
    refine le_trans ((div_le_iff₀ (Real.exp_pos _)).mpr
      (show u ≤ 4 * Real.exp (u / 4) by linarith [Real.add_one_le_exp (u / 4)])) ?_
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    exact (mul_le_of_le_one_left hd.le (by linarith)).trans (by linarith)

private theorem factor (u s : ℝ) (hs : -1 ≤ s) :
    chi (u + s) = Real.exp (-|u| / 2) *
      ((d u ^ 2 + (u * d u + d u * s) ^ 2) * Real.exp (-s) *
        Real.smoothTransition (1 + (min u 1 + s))) := by
  have ht : Real.smoothTransition (1 + (u + s)) =
      Real.smoothTransition (1 + (min u 1 + s)) := by
    rcases le_total u 1 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + (u + s)),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + (1 + s))]
  have he : Real.exp (-(u + s)) = Real.exp (-|u| / 2) * d u ^ 2 * Real.exp (-s) := by
    rw [d, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [chi, ht, he]
  ring

private abbrev Coeff (n : ℕ) := ℝ × ℝ × ℝ × ℝ × Source n
private abbrev Params (n : ℕ) := Coeff n × Source n

private def delta (p : Params n) : ℝ :=
  -(2 * ⟪p.1.2.2.2.2, p.2⟫_ℝ + p.1.2.2.2.1 * ‖p.2‖ ^ 2)

private def profile (p : Params n) : ℝ :=
  (p.1.1 ^ 2 + (p.1.2.1 + p.1.1 * delta p) ^ 2) * Real.exp (-delta p) *
    Real.smoothTransition (1 + (p.1.2.2.1 + delta p))

private theorem smooth_profile (n : ℕ) : ContDiff ℝ ∞ (profile (n := n)) := by
  have h₁ : ContDiff ℝ ∞ (fun p : Params n => p.1.1) := contDiff_fst.fst
  have h₂ : ContDiff ℝ ∞ (fun p : Params n => p.1.2.1) := contDiff_fst.snd.fst
  have h₃ : ContDiff ℝ ∞ (fun p : Params n => p.1.2.2.1) := contDiff_fst.snd.snd.fst
  have hb : ContDiff ℝ ∞ (fun p : Params n => p.1.2.2.2.1) := contDiff_fst.snd.snd.snd.fst
  have hv : ContDiff ℝ ∞ (fun p : Params n => p.1.2.2.2.2) := contDiff_fst.snd.snd.snd.snd
  have ht : ContDiff ℝ ∞ (fun p : Params n => p.2) := contDiff_snd
  have hd : ContDiff ℝ ∞ (delta (n := n)) :=
    ((contDiff_const.mul (hv.inner ℝ ht)).add (hb.mul (ht.norm_sq ℝ))).neg
  exact (((h₁.pow 2).add ((h₂.add (h₁.mul hd)).pow 2)).mul
    (Real.contDiff_exp.comp hd.neg)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (h₃.add hd)))

private def base (R lam u : ℝ) (x : Source n) : Params n :=
  ((d u, u * d u, min u 1, (R ^ 2 * lam ^ 2)⁻¹, (R * lam ^ 2)⁻¹ • x), 0)

private def shift (n : ℕ) (R : ℝ) : Source n →L[ℝ] Params n :=
  R • ContinuousLinearMap.inr ℝ (Coeff n) (Source n)

private theorem shift_le (n : ℕ) (hR : 0 < R) : ‖shift n R‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR.le
  intro y
  change ‖R • ((0 : Coeff n), y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hR.le, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)]

private theorem in_ball (hR : 1 ≤ R) (hl : 1 ≤ lam) (x : Source n)
    (hx : ‖x‖ < 3 * R) {u : ℝ} (hu : -1 ≤ u) :
    base R lam u x ∈ closedBall 0 (4 + Real.exp 1) := by
  have hr := zero_lt_one.trans_le hR
  have hl₁ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
  have hbig : (3 : ℝ) ≤ 4 + Real.exp 1 := by linarith [Real.exp_pos 1]
  have hv : ‖(R * lam ^ 2)⁻¹ • x‖ ≤ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (R * lam ^ 2)⁻¹),
      inv_mul_le_iff₀ (by positivity : 0 < R * lam ^ 2)]
    exact hx.le.trans (by rw [mul_comm 3]; gcongr; exact le_mul_of_one_le_right hr.le hl₁)
  have hb : ‖(R ^ 2 * lam ^ 2)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2 * lam ^ 2)⁻¹)]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hl₁)
  have ht : ‖min u 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min hu (by norm_num), min_le_right _ _⟩
  simp only [mem_closedBall, dist_zero_right, base, Prod.norm_def, norm_zero, max_le_iff]
  exact ⟨⟨(coeff hu).1, (coeff hu).2, ht.trans (by linarith),
    hb.trans (by linarith), hv.trans hbig⟩, by positivity⟩

private theorem delta_eq (hr : 0 < R) (hl : 0 < lam) (u : ℝ) (x y : Source n) :
    delta (base R lam u x + shift n R y) =
      (R ^ 2 - ‖x + y‖ ^ 2 / lam ^ 2) - (R ^ 2 - ‖x‖ ^ 2 / lam ^ 2) := by
  have he : base R lam u x + shift n R y = ((base R lam u x).1, R • y) := by
    change ((base R lam u x).1 + R • (0 : Coeff n), (0 : Source n) + R • y) = _
    rw [smul_zero, add_zero, zero_add]
  rw [he]
  simp only [delta, base, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg hr.le]
  field_simp
  ring

private def level (R lam : ℝ) (x : Source n) := R ^ 2 - ‖x‖ ^ 2 / lam ^ 2

private theorem level_cont (n : ℕ) (R lam : ℝ) : Continuous (level (n := n) R lam) :=
  continuous_const.sub ((continuous_id.norm.pow 2).div_const _)

private theorem rescale (hr : 0 < R) (hl : 0 < lam) (x : Source n) :
    (fun y => chi (level R lam (x + y))) =ᶠ[𝓝 0]
      Real.exp (-|level R lam x| / 2) •
        ((fun p => profile (base R lam (level R lam x) x + p)) ∘ shift n R) := by
  let u := level R lam x
  have hc : Continuous (fun y => level R lam (x + y)) :=
    (level_cont n R lam).comp (continuous_const.add continuous_id)
  have hh : ∀ᶠ y in 𝓝 (0 : Source n), u - 1 < level R lam (x + y) :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp [u])
  filter_upwards [hh] with y hy
  let s := level R lam (x + y) - u
  have hs : -1 ≤ s := by unfold s; linarith
  have hf := factor u s hs
  rw [show u + s = level R lam (x + y) by unfold s; ring] at hf
  refine hf.trans ?_
  have he : base R lam u x + shift n R y = ((base R lam u x).1, R • y) := by
    change ((base R lam u x).1 + R • (0 : Coeff n), (0 : Source n) + R • y) = _
    rw [smul_zero, add_zero, zero_add]
  change _ = Real.exp (-|u| / 2) * profile (base R lam u x + shift n R y)
  rw [profile, delta_eq hr hl, he]
  rfl

private theorem local_eq {f g : Source n → ℝ} {x : Source n} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds k

private theorem norm_rescale (hr : 0 < R) (hl : 0 < lam) (x : Source n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => chi (level R lam y)) x‖ ≤
      R ^ k * ‖iteratedFDeriv ℝ k profile (base R lam (level R lam x) x)‖ *
        Real.exp (-|level R lam x| / 2) := by
  have hd : ContDiff ℝ ∞ (fun p => profile (base R lam (level R lam x) x + p)) :=
    (smooth_profile n).comp (contDiff_const.add contDiff_id)
  have hi : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun y : Source n => chi (level R lam y)) k x 0
  rw [add_zero] at ht
  rw [← ht, local_eq (rescale hr hl x) k, iteratedFDeriv_const_smul_apply
    (((hd.comp (shift n R).contDiff).of_le hi).contDiffAt), norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, (shift n R).iteratedFDeriv_comp_right hd 0 hi,
    map_zero, iteratedFDeriv_comp_add_left, add_zero, mul_comm (Real.exp _), mul_comm (R ^ k)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shift_le n hr) k)
    (norm_nonneg _)

/-- The real derivative of order k costs at most R^k, uniformly in the
scale parameter, while retaining exponential decay in the shell coordinate. -/
theorem shell (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ x : Source n,
        ‖iteratedFDeriv ℝ k (fun ξ : Source n => chi (R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2)) x‖ ≤
          R ^ k * C * Real.exp (-|R ^ 2 - ‖x‖ ^ 2 / lam ^ 2| / 2) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Params n) (4 + Real.exp 1)).exists_bound_of_continuousOn
    ((smooth_profile n).continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro R lam hR hl hl' x
  have hr := zero_lt_one.trans_le hR
  have hl₀ := zero_lt_one.trans_le hl
  change ‖iteratedFDeriv ℝ k (fun ξ => chi (level R lam ξ)) x‖ ≤
    R ^ k * max 0 C * Real.exp (-|level R lam x| / 2)
  rcases le_or_gt (-1) (level R lam x) with hu|hu
  · have hb := in_ball hR hl x (norm_lt hR hl hl' x hu) hu
    exact (norm_rescale hr hl₀ x k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hC _ hb).trans (le_max_right _ _)) (by positivity)) (Real.exp_pos _).le)
  · have he : (fun ξ : Source n => chi (level R lam ξ)) =ᶠ[𝓝 x] (fun _ => 0) := by
      have hh : ∀ᶠ ξ in 𝓝 x, level R lam ξ < -1 :=
        (level_cont n R lam).continuousAt.eventually_lt continuousAt_const hu
      exact hh.mono fun _ h => le_neg_one h.le
    rw [local_eq he, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    positivity

end
end SedenionicHopf.DualCutoff
