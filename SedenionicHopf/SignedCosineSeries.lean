import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-!
# A uniform Hessian bound for signed cosine series

In Proposition 20.6 the zero mode contributes to the diagonal but not its
Hessian. Summability at orders zero and two suffices for the actual second
Fréchet derivative and its uniform bound.
-/

namespace SedenionicHopf.SignedCosineSeries

open Real

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def series (c : ι → ℝ) (p : ι → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∑' i, c i * Real.cos (p i x)

variable (c : ι → ℝ) (p : ι → E →L[ℝ] ℝ)

private def first (i : ι) (x : E) : E →L[ℝ] ℝ :=
  (-c i * sin (p i x)) • p i

private def second (i : ι) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (-c i * cos (p i x)) • ((p i).smulRight (p i))

private theorem first_deriv (i : ι) (x : E) :
    HasFDerivAt (fun y => c i * cos (p i y)) (first c p i x) x := by
  convert ((p i).hasFDerivAt (x := x)).cos.const_mul (c i) using 1
  ext w
  simp only [first, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem second_deriv (i : ι) (x : E) :
    HasFDerivAt (first c p i) (second c p i x) x := by
  convert ((((p i).hasFDerivAt (x := x)).sin).const_mul (-c i)).smul_const (p i) using 1
  ext w v
  simp only [second, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

private theorem norm_first (i : ι) (x : E) :
    ‖first c p i x‖ ≤ |c i| * ‖p i‖ := by
  apply (norm_smul_le (-c i * sin (p i x)) (p i)).trans
  rw [Real.norm_eq_abs, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) (norm_nonneg (p i))

private theorem norm_second (i : ι) (x : E) :
    ‖second c p i x‖ ≤ |c i| * ‖p i‖^2 := by
  have he : second c p i x = ((-c i * cos (p i x)) • p i).smulRight (p i) := by
    ext v w
    simp only [second, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  rw [he, ContinuousLinearMap.norm_smulRight_apply, sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (p i))
  apply (norm_smul_le (-c i * cos (p i x)) (p i)).trans
  rw [Real.norm_eq_abs, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) (norm_nonneg (p i))

private theorem norm_series_le {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ι → F) {g : ι → ℝ} (hg : Summable g) (hf : ∀ i, ‖f i‖ ≤ g i) :
    ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have ht : Summable (fun i => ‖f i‖) := Summable.of_nonneg_of_le
    (fun i => norm_nonneg _) hf hg
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hf hg)

variable {c p} {g : ι → ℝ}

/-- A single summable majorant for the second moments controls the Hessian. -/
theorem smooth_hessian (h0 : Summable fun i => |c i|) (hg : Summable g)
    (h2 : ∀ i, |c i| * ‖p i‖^2 ≤ g i) :
    ContDiff ℝ 2 (series c p) ∧ ∀ x w,
      |fderiv ℝ (fderiv ℝ (series c p)) x w w| ≤ (∑' i, g i) * ‖w‖^2 := by
  have h1 : Summable (fun i => |c i| * ‖p i‖) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (h0.add hg)
    have h : ‖p i‖ ≤ 1 + ‖p i‖^2 := by nlinarith [sq_nonneg (‖p i‖ - 1)]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (c i)), h2 i]
  have hs (x : E) : Summable (fun i => c i * cos (p i x)) := by
    refine h0.of_norm_bounded _ fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hd (x : E) : HasFDerivAt (series c p) (∑' i, first c p i x) x :=
    hasFDerivAt_tsum (f := fun i y => c i * cos (p i y)) (f' := first c p)
      h1 (first_deriv c p) (norm_first c p) (hs x) x
  have hb (i : ι) (x : E) : ‖second c p i x‖ ≤ g i := (norm_second c p i x).trans (h2 i)
  have hn (x : E) : HasFDerivAt (fderiv ℝ (series c p)) (∑' i, second c p i x) x := by
    rw [show fderiv ℝ (series c p) = fun y => ∑' i, first c p i y from
      funext fun y => (hd y).fderiv]
    exact hasFDerivAt_tsum (f := first c p) (f' := second c p)
      hg (second_deriv c p) hb (h1.of_norm_bounded _ fun i => norm_first c p i x) x
  constructor
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr
      ⟨fun x => (hn x).differentiableAt, ?_⟩⟩
    rw [show fderiv ℝ (fderiv ℝ (series c p)) = fun x => ∑' i, second c p i x from
      funext fun x => (hn x).fderiv]
    refine continuous_tsum (f := second c p) (fun i => ?_) hg hb
    exact (continuous_const.mul (Real.continuous_cos.comp (p i).continuous)).smul continuous_const
  · intro x w
    let L := ∑' i, second c p i x
    have hsum : ‖L‖ ≤ ∑' i, g i := norm_series_le (fun i => second c p i x) hg (fun i => hb i x)
    rw [(hn x).fderiv, ← Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((L w).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))) (norm_nonneg _))

end
end SedenionicHopf.SignedCosineSeries
