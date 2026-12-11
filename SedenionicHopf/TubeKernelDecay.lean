import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Data.Complex.FiniteDimensional
import SedenionicHopf.FourierPositive

/-!
# Uniform decay of compactly supported multipliers

For the normalized frequency variables in Theorem 20.19 we need a single
constant valid for every multiplier, including complex-valued ones.
We integrate by parts in the direction of the spatial point.
-/

namespace SedenionicHopf.TubeKernelDecay

open MeasureTheory Metric Complex
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}

private theorem first (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (u y : E) : |⟪y,u⟫| * ‖𝓕 f y‖ ≤ ‖𝓕 (fun x => fderiv ℝ f x u) y‖ := by
  have hi : Integrable (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv ℝ)
  have ht : 𝓕 (fun x => fderiv ℝ f x u) y = (2 * π * I * (⟪y,u⟫ : ℝ)) * 𝓕 f y := by
    rw [← Real.fourierIntegral_continuousLinearMap_apply hi,
      Real.fourierIntegral_fderiv (hf.continuous.integrable_of_hasCompactSupport hc)
        (hf.differentiable (by simp)) hi, VectorFourier.fourierSMulRight_apply]
    simp only [ContinuousLinearMap.neg_apply, show (innerSL ℝ) y u = ⟪y,u⟫ by rfl,
      real_smul, smul_eq_mul, ofReal_neg]
    ring
  rw [ht, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])) (norm_nonneg _)

private theorem direction (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (u : E) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    ∃ d : E → ℂ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧
      (∀ (i : ℕ) x, ‖iteratedFDeriv ℝ i d x‖ ≤ ‖iteratedFDeriv ℝ (i + k) f x‖) ∧
      (∀ y, |⟪y,u⟫| ^ k * ‖𝓕 f y‖ ≤ ‖𝓕 d y‖) := by
  induction k with
  | zero => exact ⟨f,hf,hc,fun _ _ => le_rfl,fun y => by simp⟩
  | succ k ih =>
    obtain ⟨d,hd,ht,hb,hv⟩ := ih
    have h := (contDiff_infty_iff_fderiv.mp hd).2
    refine ⟨fun x => fderiv ℝ d x u, h.clm_apply contDiff_const, ht.fderiv_apply ℝ u, fun i x => ?_, fun y => ?_⟩
    · refine (norm_iteratedFDeriv_clm_apply_const h.contDiffAt
        (by exact_mod_cast le_top)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
      rw [norm_iteratedFDeriv_fderiv, show i + (k + 1) = i + 1 + k by omega]
      exact hb (i + 1) x
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)).trans (first hd ht u y)

private theorem order {M D : ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 M)
    (k : ℕ) (hb : ∀ z : E, ‖z‖ ≤ M → ‖iteratedFDeriv ℝ k f z‖ ≤ D)
    (u : E) (hu : ‖u‖ ≤ 1) (y : E) :
    |⟪y,u⟫| ^ k * ‖𝓕 f y‖ ≤ D * volume.real (closedBall (0 : E) M) := by
  have hc : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs
  obtain ⟨d,_,_,hd,hg⟩ := direction hf hc u hu k
  have hh (x : E) : ‖d x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
    have ht := hd 0 x
    rw [norm_iteratedFDeriv_zero, Nat.zero_add] at ht
    exact ht
  have hz (x : E) (hx : x ∉ closedBall (0 : E) M) : ‖d x‖ = 0 := by
    have he : iteratedFDeriv ℝ k f x = 0 := by
      exact Classical.byContradiction (fun hn => hx (hs
        (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn)))
    exact le_antisymm ((hh x).trans (by rw [he,norm_zero])) (norm_nonneg _)
  refine (hg y).trans ((FourierPositive.norm_transform_le volume d y).trans ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
    measure_closedBall_lt_top (fun x hx => ?_))
  rw [norm_norm]
  exact (hh x).trans (hb x (by simpa using hx))

/-- A weighted pointwise bound requiring only orders zero and N. -/
theorem bound {N : ℕ} {M D : ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 M)
    (hb : ∀ k ∈ ({0,N} : Finset ℕ), ∀ z : E, ‖z‖ ≤ M → ‖iteratedFDeriv ℝ k f z‖ ≤ D)
    (y : E) : (1 + ‖y‖ + ‖y‖)^N * ‖𝓕⁻ f y‖ ≤
      3^N * (D * volume.real (closedBall (0 : E) M)) := by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  by_cases hy : 1 ≤ ‖y‖
  · have hp : 0 < ‖-y‖ := by rw [norm_neg]; linarith
    let u := ‖-y‖⁻¹ • (-y)
    have hu : ‖u‖ ≤ 1 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ ‖-y‖⁻¹ by positivity),
        inv_mul_cancel₀ hp.ne']
    have he : |⟪-y,u⟫| = ‖y‖ := by
      unfold u
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hp.ne', one_mul, abs_of_pos hp, norm_neg]
    have h := order hf hs N (hb N (by simp)) u hu (-y)
    rw [he] at h
    calc
      _ ≤ (3 * ‖y‖)^N * ‖𝓕 f (-y)‖ := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith only [hy]) _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := order hf hs 0 (hb 0 (by simp)) 0 (by simp) (-y)
    rw [pow_zero, one_mul] at h
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hy]) _) h
      (norm_nonneg _) (by positivity)

end
end SedenionicHopf.TubeKernelDecay
