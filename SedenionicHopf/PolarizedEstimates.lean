import SedenionicHopf.PolarizedKernel
import SedenionicHopf.SignedCosineSeries
import SedenionicHopf.EuclideanWirtinger

/-!
# Positive diagonal and uniform Hessian estimate in Proposition 20.6

Taking all initial phases zero and using the lengths of the lattice
frequencies gives a Gaussian majorant for the full operator Hessian.
The separate signed moment at order zero gives uniform positivity.
-/

namespace SedenionicHopf.PolarizedEstimates

open Real Filter PolarizedMultiplier PolarizedKernel PolarizedGaussian EuclideanWirtinger
open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} {b : ι → Source n} {μ : ℝ}

private def phase (q : ℕ) (v : Source n) : Source n →L[ℝ] ℝ :=
  (2 * π * q) • Complex.imCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

private theorem phase_apply (q : ℕ) (v x : Source n) :
    phase q v x = 2 * π * q * (⟪v, x⟫_ℂ).im := rfl

private theorem norm_phase_le (q : ℕ) (v : Source n) :
    ‖phase q v‖ ≤ 2 * π * q * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [phase_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * π * q), mul_assoc _ ‖v‖ ‖w‖]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm v w)) (by positivity : (0 : ℝ) ≤ 2 * π * q)

omit [LinearOrder ι] in
private theorem point_gap (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    ∀ r s, r ≠ s → μ ≤ ‖point b r - point b s‖^2 := by
  intro r s hrs
  simpa only [sub_eq_add_neg, point_add, point_neg] using hmin (r-s) (sub_ne_zero.mpr hrs)

private theorem sign_le (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) :
    |(chi q B r).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_chi q B r)

omit [LinearOrder ι] in
private def majorant (q : ℕ) (b : ι → Source n) (r : ι → ℤ) : ℝ :=
  exp (-(π * q / 2) * ‖point b r‖ ^ 2) * (2 * π * q * ‖point b r‖)^2

omit [LinearOrder ι] in
private theorem majorant_eq (q : ℕ) (b : ι → Source n) (r : ι → ℤ) :
    majorant q b r = -mode (point b) q 2 (fun _ => 1) (fun _ => 0)
      (fun s => ‖point b s‖) r 0 := by
  simp [majorant, mode, show (2 : ℝ) * (π / 2) = π by ring]

omit [LinearOrder ι] in
private theorem majorant_bound (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    {q : ℕ} (hq : 0 < q) :
    Summable (majorant q b) ∧
    (∑' r, majorant q b r) ≤ tailConst (point b) μ 2 * q^2 * exp (-(π * μ / 2) * q) := by
  have hgap := point_gap hmin
  have h0 : point b 0 = 0 := by simp [point]
  have hc (i : ι → ℤ) : |(fun _ => (1 : ℝ)) i| ≤ 1 := by simp
  have hf (i : ι → ℤ) : |(fun s => ‖point b s‖) i| ≤ ‖point b i‖ := by simp
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  constructor
  · refine ((summable_mode (sqrt_pos.mpr hμ) (separation hμ hgap)
      (zero_lt_one.trans_le hq') hc hf 2 (fun _ => 0) 0).neg).congr ?_
    exact fun r => (majorant_eq q b r).symm
  · have h := moment_le hμ hgap h0 hq' hc rfl hf (phase := fun _ => 0) rfl 2 0
    simp only [OfNat.ofNat_ne_zero, if_false, sub_zero, moment] at h
    simp_rw [majorant_eq]
    rw [tsum_neg, show -(π * μ / 2) * q = -π * (q : ℝ) * μ / 2 by ring]
    exact (neg_le_abs _).trans h

private theorem diagonal_hessian (B : ι → ι → ℤ) (hμ : 0 < μ)
    (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) {q : ℕ} (hq : 0 < q) :
    ContDiff ℝ 2 (normalizedDiagonal n q b B) ∧ ∀ x w,
      |fderiv ℝ (fderiv ℝ (normalizedDiagonal n q b B)) x w w| ≤
        tailConst (point b) μ 2 * q ^ 2 * exp (-(π * μ / 2) * q) * ‖w‖^2 := by
  let c (r : ι → ℤ) := (chi q B r).re * exp (-(π * q / 2) * ‖point b r‖^2)
  let p (r : ι → ℤ) := phase q (point b r)
  have hrep : normalizedDiagonal n q b B = SignedCosineSeries.series c p := by
    funext z
    exact normalizedDiagonal_eq n hq B hμ hmin z
  have hc (r : ι → ℤ) : |c r| ≤ exp (-(π * q / 2) * ‖point b r‖^2) := by
    rw [show c r = (chi q B r).re * exp (-(π * q / 2) * ‖point b r‖^2) from rfl, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (sign_le q B r)
  have h0 : Summable fun r => |c r| := by
    refine Summable.of_nonneg_of_le (fun r => abs_nonneg _) hc ?_
    simpa only [pow_zero, one_mul] using summable_weight (sqrt_pos.mpr hμ)
      (point_separated hmin) (by positivity : 0 < π * q / 2) 0
  have hp (r : ι → ℤ) : |c r| * ‖p r‖^2 ≤ majorant q b r :=
    mul_le_mul (hc r) (pow_le_pow_left₀ (norm_nonneg _) (norm_phase_le q (point b r)) 2)
      (sq_nonneg _) (exp_pos _).le
  obtain ⟨hs, hb⟩ := majorant_bound hμ hmin hq
  obtain ⟨hd, hh⟩ := SignedCosineSeries.smooth_hessian (p := p) h0 hs hp
  rw [hrep]
  exact ⟨hd, fun x w => (hh x w).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

/-- For a positive squared minimum, all sufficiently large degrees have
a uniformly positive diagonal and the required Hessian bound. -/
theorem eventual_estimates (B : ι → ι → ℤ) (hμ : 0 < μ)
    (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℕ in atTop,
      ContDiff ℝ 2 (normalizedDiagonal n q b B) ∧
      (∀ x, 1 / 2 ≤ normalizedDiagonal n q b B x) ∧
      (∀ x w, |fderiv ℝ (fderiv ℝ (normalizedDiagonal n q b B)) x w w| ≤
        M * q ^ 2 * exp (-(π * μ / 2) * q) * ‖w‖^2) := by
  have h0 : point b 0 = 0 := by simp [point]
  have ht := tendsto_natCast_atTop_atTop.eventually (eventually_half hμ (point_gap hmin) h0)
  refine ⟨max 1 (tailConst (point b) μ 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with q he hq
  obtain ⟨hd, hh⟩ := diagonal_hessian B hμ hmin hq
  refine ⟨hd, fun x => ?_, fun x w => (hh x w).trans ?_⟩
  · have hc0 : (chi q B 0).re = 1 := by simp [chi, upper]
    have hp0 : (⟪point b 0, x⟫_ℂ).im = 0 := by simp [h0]
    have hf (r : ι → ℤ) : |(⟪point b r, (0 : Source n)⟫_ℂ).im| ≤ ‖point b r‖ := by simp
    have h := he (fun r => (chi q B r).re) (fun r => (⟪point b r, x⟫_ℂ).im)
      (fun r => (⟪point b r, (0 : Source n)⟫_ℂ).im) (sign_le q B) hc0 hf hp0 0
    rw [← line_eq_moment n hq B hμ hmin x 0 0] at h
    simpa using h
  · gcongr
    exact le_max_right _ _

end
end SedenionicHopf.PolarizedEstimates
