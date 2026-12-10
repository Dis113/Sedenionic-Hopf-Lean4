import SedenionicHopf.WindowDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives of the truncated Gaussian window

For the scales in equation `windowder33`, the compactly supported window
`U = W θ` admits a single smooth profile in the parameters `1/Q`, `x/Q²`
and the displacement divided by `Q`. All three arguments lie in the
closed unit ball when taking derivatives at zero displacement on the
support. Compactness gives a bound uniform in the directions and in the
scale, retaining the original Gaussian factor at every order.
-/

namespace SedenionicHopf.WindowDerivatives

open Metric Set EuclideanWirtinger GaussianWindowNorms GaussianCutoff WindowDecay
open scoped Real InnerProductSpace ContDiff

noncomputable section

variable {n : ℕ} {U : Source n → ℝ} {T κ Q : ℝ}

/-- Iterated real directional derivatives, with the newest direction first. -/
def Ds : List (Source n) → (Source n → ℝ) → Source n → ℝ
  | [], U => U
  | u :: l, U => fun x => fderiv ℝ (Ds l U) x u

@[simp] theorem Ds_nil (U : Source n → ℝ) : Ds [] U = U := rfl

theorem Ds_cons (u : Source n) (l : List (Source n)) (U : Source n → ℝ) :
    Ds (u :: l) U = fun x => fderiv ℝ (Ds l U) x u := rfl

theorem regular (n : ℕ) (S : ℝ) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ ∞ (fun x : Source n => W S x * theta T x) ∧
    HasCompactSupport (fun x : Source n => W S x * theta T x) ∧
    tsupport (fun x : Source n => W S x * theta T x) ⊆ ball 0 T := by
  have hw : ContDiff ℝ ∞ (W (n := n) S) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const _)
  have hz (x : Source n) (hx : x ∉ closedBall (0 : Source n) (T/3)) :
      W S x * theta T x = 0 := by
    rw [theta_eq_zero hT (fun h => hx (ball_subset_closedBall h)), mul_zero]
  refine ⟨hw.mul (smooth T), HasCompactSupport.intro (isCompact_closedBall _ _) hz, ?_⟩
  exact (closure_minimal (Function.support_subset_iff'.mpr hz) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith : T/3 < T))

theorem regular_Ds (h : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (l : List (Source n)) :
    ContDiff ℝ ∞ (Ds l U) ∧ HasCompactSupport (Ds l U) ∧ tsupport (Ds l U) ⊆ ball 0 T := by
  induction l with
  | nil => exact h
  | cons u l ih =>
    refine ⟨(contDiff_infty_iff_fderiv.mp ih.1).2.clm_apply contDiff_const,
      ih.2.1.fderiv_apply ℝ u, Subset.trans ?_ ih.2.2⟩
    apply closure_minimal _ (isClosed_tsupport _)
    apply Function.support_subset_iff'.mpr
    intro x hx
    simp only [Ds_cons, fderiv_of_not_mem_tsupport ℝ hx]
    rfl

private theorem norm_Ds (h : ContDiff ℝ ∞ U) (l : List (Source n))
    (hl : ∀ u ∈ l, ‖u‖ ≤ 1) (x : Source n) :
    ContDiff ℝ ∞ (Ds l U) ∧ ∀ i : ℕ,
      ‖iteratedFDeriv ℝ i (Ds l U) x‖ ≤ ‖iteratedFDeriv ℝ (i + l.length) U x‖ := by
  induction l with
  | nil => exact ⟨h, fun _ => le_rfl⟩
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hs,hi⟩ := ih hl
    have hf := (contDiff_infty_iff_fderiv.mp hs).2
    refine ⟨hf.clm_apply contDiff_const, fun i => ?_⟩
    rw [Ds_cons]
    refine (norm_iteratedFDeriv_clm_apply_const hf.contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
    rw [norm_iteratedFDeriv_fderiv, List.length_cons, show i + (l.length + 1) =
      i + 1 + l.length by omega]
    exact hi (i + 1)

private abbrev Params (n : ℕ) := (ℝ × Source n) × Source n

private def profile (κ : ℝ) (p : Params n) : ℝ :=
  Real.exp (-π / κ ^ 2 * (2 * ⟪p.1.2, p.2⟫_ℝ + p.1.1 * ‖p.2‖ ^ 2)) *
    theta 1 (p.1.2 + p.1.1 • p.2)

private theorem smooth_profile (n : ℕ) (κ : ℝ) :
    ContDiff ℝ ∞ (profile (n := n) κ) := by
  have ha : ContDiff ℝ ∞ (fun p : Params n => p.1.1) := contDiff_fst.fst
  have hb : ContDiff ℝ ∞ (fun p : Params n => p.1.2) := contDiff_fst.snd
  have hc : ContDiff ℝ ∞ (fun p : Params n => p.2) := contDiff_snd
  exact (Real.contDiff_exp.comp (contDiff_const.mul
    ((contDiff_const.mul (hb.inner ℝ hc)).add (ha.mul (hc.norm_sq ℝ))))).mul
    ((smooth 1).comp (hb.add (ha.smul hc)))

private def base (Q : ℝ) (x : Source n) : Params n := ((Q⁻¹, (Q ^ 2)⁻¹ • x), 0)

private def shift (n : ℕ) (Q : ℝ) : Source n →L[ℝ] Params n :=
  Q⁻¹ • ContinuousLinearMap.inr ℝ (ℝ × Source n) (Source n)

private theorem shift_le (n : ℕ) (hQ : 0 < Q) : ‖shift n Q‖ ≤ Q⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖Q⁻¹ • ((0 : ℝ × Source n), y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ Q⁻¹), Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)]

private theorem rescale (hκ : 0 < κ) (hQ : 0 < Q) (x : Source n) :
    (fun y => W (width κ Q) (x + y) * theta (Q ^ 2) (x + y)) =
      W (width κ Q) x • ((fun p => profile κ (base Q x + p)) ∘ shift n Q) := by
  funext y
  have he : base Q x + shift n Q y = ((Q⁻¹, (Q ^ 2)⁻¹ • x), Q⁻¹ • y) := by
    change ((Q⁻¹, (Q ^ 2)⁻¹ • x) + Q⁻¹ • (0 : ℝ × Source n), (0 : Source n) + Q⁻¹ • y) = _
    rw [smul_zero, add_zero, zero_add]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, he, profile, ← mul_assoc]
  congr 1
  · rw [W, W, ← Real.exp_add, width_sq κ hQ.le, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ Q⁻¹)]
    congr 1
    field_simp
    ring
  · simp only [theta, inv_one, one_smul, smul_add, smul_smul, sq, mul_inv, one_mul]

private theorem profile_bound (n k : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, i ≤ k → ∀ z ∈ closedBall (0 : Params n) 1,
      ‖iteratedFDeriv ℝ i (profile κ) z‖ ≤ C := by
  have hi (i : ℕ) := (isCompact_closedBall (0 : Params n) 1).exists_bound_of_continuousOn
    ((smooth_profile n κ).continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hi 0
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i h z hz => ?_⟩
    rw [Nat.eq_zero_of_le_zero h]
    exact (hC z hz).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨C,hC⟩ := hi (k+1)
    refine ⟨max A C, lt_of_lt_of_le hA (le_max_left _ _), fun i h z hz => ?_⟩
    rcases h.eq_or_lt with rfl|hl
    · exact (hC z hz).trans (le_max_right _ _)
    · exact (ha i (by omega) z hz).trans (le_max_left _ _)

private theorem norm_rescale (hκ : 0 < κ) (hQ : 0 < Q) (x : Source n) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => W (width κ Q) y * theta (Q ^ 2) y) x‖ ≤
      ‖iteratedFDeriv ℝ i (profile κ) (base Q x)‖ * (Q⁻¹) ^ i * W (width κ Q) x := by
  have hd : ContDiff ℝ ∞ (fun p => profile κ (base Q x + p)) :=
    (smooth_profile n κ).comp (contDiff_const.add contDiff_id)
  have hi : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun y : Source n => W (width κ Q) y * theta (Q ^ 2) y) i x 0
  rw [add_zero] at ht
  rw [← ht, rescale hκ hQ, iteratedFDeriv_const_smul_apply
    (((hd.comp (shift n Q).contDiff).of_le hi).contDiffAt), norm_smul,
    Real.norm_of_nonneg (show 0 ≤ W (width κ Q) x from (Real.exp_pos _).le),
    (shift n Q).iteratedFDeriv_comp_right hd 0 hi, map_zero, iteratedFDeriv_comp_add_left,
    add_zero, mul_comm (W _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shift_le n hQ) i)
    (norm_nonneg _)

/-- A single constant for all real directions of norm at most one and all
orders through `k`. Each derivative saves one full inverse power of `Q`. -/
theorem uniform (n k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ l : List (Source n), l.length ≤ k →
      (∀ u ∈ l, ‖u‖ ≤ 1) → ∀ x,
        |Ds l (fun y => W (width κ Q) y * theta (Q ^ 2) y) x| ≤
          C * (Q⁻¹) ^ l.length * W (width κ Q) x := by
  obtain ⟨C,hC,hb⟩ := profile_bound n k κ
  refine ⟨C,hC,fun Q hQ l hk hl x => ?_⟩
  have hq := zero_lt_one.trans_le hQ
  have hr := regular n (width κ Q) (show 0 < Q ^ 2 by positivity)
  have hw : 0 < W (width κ Q) x := Real.exp_pos _
  by_cases hx : x ∈ ball (0 : Source n) (Q ^ 2)
  · have hz : base Q x ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right, base, Prod.norm_def, Prod.norm_def,
        Real.norm_of_nonneg (by positivity : 0 ≤ Q⁻¹), norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (Q ^ 2)⁻¹), norm_zero, max_le_iff, max_le_iff]
      refine ⟨⟨inv_le_one_of_one_le₀ hQ, ?_⟩, zero_le_one⟩
      rw [inv_mul_le_iff₀ (by positivity : 0 < Q ^ 2), mul_one]
      exact (mem_ball_zero_iff.mp hx).le
    have h := (norm_Ds hr.1 l hl x).2 0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h
    exact (h.trans (norm_rescale hκ hq x _)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb _ hk _ hz) (by positivity)) hw.le)
  · rw [image_eq_zero_of_nmem_tsupport (fun h => hx ((regular_Ds hr l).2.2 h)), abs_zero]
    positivity

end
end SedenionicHopf.WindowDerivatives
