import SedenionicHopf.FourierScaling
import SedenionicHopf.GaussianSchwartz

/-!
# A Fourier-positive test compensating Gaussian smoothing

The truncated exponential removes the first k Taylor terms of the error
in the heat multiplier. Multiplication by a quadratic polynomial is a
continuous linear operation on Schwartz space. Its iterates and the
Schwartz Fourier equivalence construct the actual test in Lemma 20.10.
-/

namespace SedenionicHopf.GaussianCorrection

open MeasureTheory FourierPositive
open scoped Real FourierTransform

noncomputable section

/-- The exponential series up to and including degree k. -/
def truncated (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), u ^ j / j.factorial

theorem truncated_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ truncated k u :=
  Finset.sum_nonneg (fun _ _ => by positivity)

/-- Compare the tail with the full series using
m! j! ≤ (m+j)! at every order. -/
theorem remainder (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) * truncated k u ∧
      1 - Real.exp (-u) * truncated k u ≤ u ^ (k+1) / (k+1).factorial := by
  have hsum : HasSum (fun j : ℕ => u ^ j / j.factorial) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ u
  have htail : Real.exp u - truncated k u ≤ Real.exp u * (u ^ (k+1) / (k+1).factorial) := by
    apply hasSum_le _ ((hasSum_nat_add_iff' (k+1)).mpr hsum) (hsum.mul_right _)
    intro j
    rw [pow_add, div_mul_div_comm]
    have hfac := Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add j (k+1))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hfac)
  have hid : 1 - Real.exp (-u) * truncated k u = Real.exp (-u) * (Real.exp u - truncated k u) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hid]
  refine ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hu _)), ?_⟩
  apply (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def quadratic (lam : ℝ) : SchwartzMap V ℂ →L[ℝ] SchwartzMap V ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    (GaussianSchwartz.hasTemperateGrowth_affine_norm_sq (V := V) 0 (π / lam))

private theorem quadratic_apply (lam : ℝ) (a : SchwartzMap V ℂ) (ξ : V) :
    quadratic lam a ξ = (π * ‖ξ‖ ^ 2 / lam) • a ξ := by
  change (0 + π / lam * ‖ξ‖ ^ 2) • a ξ = _
  congr 1
  ring

private theorem quadratic_pow (lam : ℝ) (k : ℕ) (a : SchwartzMap V ℂ) (ξ : V) :
    ((quadratic lam) ^ k) a ξ = (π * ‖ξ‖ ^ 2 / lam) ^ k • a ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, quadratic_apply, ih, smul_smul, pow_succ' _ k]

private def multiplier (lam : ℝ) (k : ℕ) (a : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  ∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ • (((quadratic lam) ^ j) a)

private theorem multiplier_apply (lam : ℝ) (k : ℕ) (a : SchwartzMap V ℂ) (ξ : V) :
    multiplier lam k a ξ = a ξ * (truncated k (π * ‖ξ‖ ^ 2 / lam) : ℂ) := by
  rw [← SchwartzMap.delta_apply ℝ ℂ ξ (multiplier lam k a), multiplier, map_sum, truncated,
    Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [SchwartzMap.delta_apply, SchwartzMap.smul_apply, quadratic_pow, smul_smul, Complex.real_smul,
    ← div_eq_inv_mul, mul_comm]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The actual test in Lemma 20.10 when the input is the dilate a_R. -/
def corrected (a : SchwartzMap V ℂ) (lam : ℝ) (k : ℕ) : SchwartzMap V ℂ :=
  (SchwartzMap.fourierTransformCLE ℂ).symm
    (multiplier lam k (SchwartzMap.fourierTransformCLE ℂ a))

theorem fourier_corrected (a : SchwartzMap V ℂ) (lam : ℝ) (k : ℕ) (ξ : V) :
    𝓕 (corrected a lam k) ξ = 𝓕 a ξ * (truncated k (π * ‖ξ‖ ^ 2 / lam) : ℂ) := by
  rw [← SchwartzMap.fourierTransformCLE_apply ℂ, corrected,
    ContinuousLinearEquiv.apply_symm_apply, multiplier_apply, SchwartzMap.fourierTransformCLE_apply]

theorem positive {a : SchwartzMap V ℂ} (ha : HasNonnegativeFourier a) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) : HasNonnegativeFourier (corrected a lam k) := by
  intro ξ
  rw [fourier_corrected]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    (ha ξ).1, zero_mul, mul_zero, add_zero, sub_zero, true_and]
  exact mul_nonneg (ha ξ).2 (truncated_nonneg _ (by positivity))

/-- A pointwise majorant for the residual after Gaussian smoothing. -/
theorem pointwise (a : SchwartzMap V ℂ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (ξ : V) :
    ‖(Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) * 𝓕 (corrected a lam k) ξ - 𝓕 a ξ‖ ≤
      ((π / lam) ^ (k+1) / (k+1).factorial) * (‖ξ‖ ^ (2*k+2) * ‖𝓕 a ξ‖) := by
  let u := π * ‖ξ‖ ^ 2 / lam
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨hn,hb⟩ := remainder k hu
  rw [fourier_corrected, norm_sub_rev]
  have he : 𝓕 a ξ - (Real.exp (-u) : ℂ) * (𝓕 a ξ * (truncated k u : ℂ)) =
      ((1 - Real.exp (-u) * truncated k u : ℝ) : ℂ) * 𝓕 a ξ := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  apply (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq
  rw [show u = (π / lam) * ‖ξ‖ ^ 2 by unfold u; ring, mul_pow, ← pow_mul,
    show 2 * (k+1) = 2*k+2 by omega]
  ring

@[simp] theorem truncated_zero (k : ℕ) : truncated k 0 = 1 := by
  induction k with
  | zero => simp [truncated]
  | succ k ih =>
    unfold truncated at *
    rw [Finset.sum_range_succ, ih, zero_pow (Nat.succ_ne_zero k), zero_div, add_zero]

@[simp] theorem fourier_corrected_zero (a : SchwartzMap V ℂ) (lam : ℝ) (k : ℕ) :
    𝓕 (corrected a lam k) 0 = 𝓕 a 0 := by
  simp [fourier_corrected]

theorem integrable_moment (a : SchwartzMap V ℂ) (m : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ m * ‖𝓕 a ξ‖) :=
  SchwartzMap.integrable_pow_mul volume (SchwartzMap.fourierTransformCLM ℂ a) m

open FourierScaling

/-- Dilation changes the Fourier moment of order m by precisely R⁻ᵐ. -/
theorem moment_dilate (a : SchwartzMap V ℂ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    (∫ ξ, ‖ξ‖ ^ m * ‖𝓕 (dilate a R hR) ξ‖) =
      (R ^ m)⁻¹ * ∫ ξ, ‖ξ‖ ^ m * ‖𝓕 a ξ‖ := by
  let g (ξ : V) := ‖ξ‖ ^ m * ‖𝓕 a ξ‖
  have hg (ξ : V) : ‖ξ‖ ^ m * ‖𝓕 (dilate a R hR) ξ‖ =
      (R ^ m)⁻¹ * (R ^ Module.finrank ℝ V * g (R • ξ)) := by
    unfold g
    rw [fourier_dilate, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hR, abs_of_pos (pow_pos hR _), mul_pow]
    field_simp
    ring
  simp_rw [hg]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume g R (hR := hR.le), smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ hR.ne')]

/-- The residual is absolutely integrable with a uniform bound after dilation. -/
theorem integrated (a : SchwartzMap V ℂ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Integrable (fun ξ => (Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) *
        𝓕 (corrected a lam k) ξ - 𝓕 a ξ) ∧
      (∫ ξ, ‖(Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) * 𝓕 (corrected a lam k) ξ - 𝓕 a ξ‖) ≤
        ((π / lam) ^ (k+1) / (k+1).factorial) * ∫ ξ, ‖ξ‖ ^ (2*k+2) * ‖𝓕 a ξ‖ := by
  let f (ξ : V) := (Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) * 𝓕 (corrected a lam k) ξ - 𝓕 a ξ
  have hm : Continuous f := by
    unfold f
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, ← SchwartzMap.fourierTransformCLM_apply ℂ a]
    exact (Continuous.mul (by fun_prop) (SchwartzMap.continuous _)).sub (SchwartzMap.continuous _)
  have hg := (integrable_moment a (2*k+2)).const_mul ((π / lam) ^ (k+1) / (k+1).factorial)
  have hf := hg.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (pointwise a hlam k))
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hf.norm hg (pointwise a hlam k)

theorem integrated_dilate (a : SchwartzMap V ℂ) {lam R : ℝ} (hlam : 0 < lam)
    (hR : 0 < R) (k : ℕ) :
    (∫ ξ, ‖(Real.exp (-(π * ‖ξ‖ ^ 2 / lam)) : ℂ) *
      𝓕 (corrected (dilate a R hR) lam k) ξ - 𝓕 (dilate a R hR) ξ‖) ≤
      ((π / lam) ^ (k+1) / (k+1).factorial) *
        ((R ^ (2*k+2))⁻¹ * ∫ ξ, ‖ξ‖ ^ (2*k+2) * ‖𝓕 a ξ‖) := by
  rw [← moment_dilate a _ hR]
  exact (integrated _ hlam k).2

end
end SedenionicHopf.GaussianCorrection
