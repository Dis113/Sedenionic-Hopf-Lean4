import SedenionicHopf.AnalyticMetricDeficitPolarization
import SedenionicHopf.AnalyticTaylorBound
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Uniform Taylor remainders from actual bounded line extensions

The complex line extensions are compared to an actual real multivariate
Taylor series by uniqueness of the restricted real power series.
-/

namespace SedenionicHopf.AnalyticMetricDeficit

open Set Metric Complex
open scoped Topology BigOperators

noncomputable section

section Contraction

variable {𝕜 V W Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Restriction of an actual power series along a contracting linear
map preserves its convergence ball and its literal coefficients. -/
theorem hasFPowerSeriesOnBall_precomp_contraction
    {f : W → Z} {p : FormalMultilinearSeries 𝕜 W Z} {x : W} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x r) (L : V →L[𝕜] W) (hL : ‖L‖ ≤ 1) :
    HasFPowerSeriesOnBall (fun y => f (x + L y)) (p.compContinuousLinearMap L) 0 r := by
  have hnorm (n : ℕ) : ‖(p.compContinuousLinearMap L) n‖ ≤ ‖p n‖ := by
    calc
      _ ≤ ‖p n‖ * ∏ _i : Fin n, ‖L‖ :=
        (p n).norm_compContinuousLinearMap_le (fun _ => L)
      _ = ‖p n‖ * ‖L‖ ^ n := by simp
      _ ≤ ‖p n‖ * 1 ^ n := by gcongr
      _ = ‖p n‖ := by simp
  refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hp.r_pos, ?_⟩
  intro y hy
  have hLy : ‖L y‖ ≤ ‖y‖ := by
    calc
      _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  have hmem : L y ∈ EMetric.ball (0 : W) r := by
    simp only [EMetric.mem_ball, edist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hLy) hy
  simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def, zero_add] using hp.hasSum hmem

end Contraction

/-- The coefficients of the actual Cauchy power series obey the
classical geometric estimate from a literal circle bound. -/
theorem norm_cauchyPowerSeries_le_of_bound {H : ℂ → ℂ} {M R : ℝ}
    (hR : 0 < R) (hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖H z‖ ≤ M) (j : ℕ) :
    ‖cauchyPowerSeries H 0 R j‖ ≤ M * R⁻¹ ^ j := by
  rw [cauchyPowerSeries, ContinuousMultilinearMap.norm_mkPiRing]
  have hcircle : ∀ z ∈ sphere (0 : ℂ) R,
      ‖(z - 0)⁻¹ ^ j • (z - 0)⁻¹ • H z‖ ≤ R⁻¹ ^ j * R⁻¹ * M := by
    intro z hz
    have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [sub_zero, norm_smul, norm_pow, norm_inv, hn]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)
  calc
    _ ≤ R * (R⁻¹ ^ j * R⁻¹ * M) :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hcircle
    _ = M * R⁻¹ ^ j := by field_simp; ring

/-- A bounded holomorphic disk extension has an explicit actual Cauchy
Taylor remainder on the inner half disk. -/
theorem norm_sub_cauchy_partialSum_le {H : ℂ → ℂ} {M R : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hH : DifferentiableOn ℂ H (closedBall 0 R))
    (hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖H z‖ ≤ M)
    {t : ℂ} (ht : ‖t‖ ≤ R / 2) (k : ℕ) :
    ‖H t - (cauchyPowerSeries H 0 R).partialSum k t‖ ≤
      (2 * M * R⁻¹ ^ k) * ‖t‖ ^ k := by
  let Rn : NNReal := ⟨R, hR.le⟩
  have hp := hH.hasFPowerSeriesOnBall (R := Rn) (show 0 < Rn from hR)
  have hsmall : R⁻¹ * ‖t‖ ≤ 1 / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hR]
    linarith
  have hq : R⁻¹ * ‖t‖ < 1 := by linarith
  have hterm (j : ℕ) :
      ‖(cauchyPowerSeries H 0 R j) (fun _ => t)‖ ≤ M * (R⁻¹ * ‖t‖) ^ j := by
    calc
      _ ≤ ‖cauchyPowerSeries H 0 R j‖ * ∏ _i : Fin j, ‖t‖ :=
        (cauchyPowerSeries H 0 R j).le_opNorm _
      _ ≤ (M * R⁻¹ ^ j) * ‖t‖ ^ j := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        exact norm_cauchyPowerSeries_le_of_bound hR hbound j
      _ = M * (R⁻¹ * ‖t‖) ^ j := by rw [mul_pow]; ring
  have htR : t ∈ EMetric.ball (0 : ℂ) (Rn : ENNReal) := by
    rw [mem_emetric_ball_zero_iff]
    exact_mod_cast (show ‖t‖ < R by linarith)
  have htail := norm_sub_le_of_geometric_bound_of_hasSum hq hterm (hp.hasSum htR) k
  have hnum : 0 ≤ M * (R⁻¹ * ‖t‖) ^ k := by positivity
  have hdenom : 0 < 1 - R⁻¹ * ‖t‖ := by linarith
  have hdiv : M * (R⁻¹ * ‖t‖) ^ k / (1 - R⁻¹ * ‖t‖) ≤
      2 * (M * (R⁻¹ * ‖t‖) ^ k) := by
    apply (div_le_iff₀ hdenom).mpr
    nlinarith [mul_nonneg hnum (show 0 ≤ 1 - 2 * (R⁻¹ * ‖t‖) by linarith)]
  calc
    _ = ‖(cauchyPowerSeries H 0 R).partialSum k t - H t‖ := norm_sub_rev _ _
    _ ≤ M * (R⁻¹ * ‖t‖) ^ k / (1 - R⁻¹ * ‖t‖) := by
      simpa only [zero_add] using htail
    _ ≤ 2 * (M * (R⁻¹ * ‖t‖) ^ k) := hdiv
    _ = (2 * M * R⁻¹ ^ k) * ‖t‖ ^ k := by rw [mul_pow]; ring

section RealDirections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniqueness identifies the actual real multivariate Taylor
polynomial on a line with the real part of the actual Cauchy Taylor
polynomial of a holomorphic extension of that line. -/
theorem partialSum_eq_re_cauchy_of_real_extension
    {f : V → ℝ} {p : FormalMultilinearSeries ℝ V ℝ} {x u : V}
    (hp : HasFPowerSeriesAt f p x) (hu : ‖u‖ ≤ 1)
    {H : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (closedBall 0 R))
    (hreal : ∀ t : ℝ, |t| < R → H (t : ℂ) = (f (x + t • u) : ℂ))
    (k : ℕ) (t : ℝ) :
    p.partialSum k (t • u) = ((cauchyPowerSeries H 0 R).partialSum k (t : ℂ)).re := by
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa [L, norm_smul, mul_comm] using mul_le_mul_of_nonneg_left hu (norm_nonneg v)
  have hpL : HasFPowerSeriesAt (fun v : ℝ => f (x + v • u))
      (p.compContinuousLinearMap L) 0 := by
    obtain ⟨r, hr⟩ := hp
    simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply] using
      (hasFPowerSeriesOnBall_precomp_contraction hr L hL).hasFPowerSeriesAt
  let q := cauchyPowerSeries H 0 R
  let Rn : NNReal := ⟨R, hR.le⟩
  let qR := Complex.reCLM.compFormalMultilinearSeries
    ((q.restrictScalars ℝ).compContinuousLinearMap Complex.ofRealCLM)
  have hOfR : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  have hq : HasFPowerSeriesOnBall H q 0 (Rn : ENNReal) :=
    hH.hasFPowerSeriesOnBall (R := Rn) (show 0 < Rn from hR)
  have hqr : HasFPowerSeriesOnBall H (q.restrictScalars ℝ) 0 (Rn : ENNReal) :=
    hq.restrictScalars
  have hqL := hasFPowerSeriesOnBall_precomp_contraction hqr Complex.ofRealCLM hOfR
  have hqRL := Complex.reCLM.comp_hasFPowerSeriesOnBall hqL
  have hqR : HasFPowerSeriesAt (fun v : ℝ => (H (v : ℂ)).re) qR 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, zero_add] using hqRL.hasFPowerSeriesAt
  have heq : (fun v : ℝ => f (x + v • u)) =ᶠ[nhds 0] (fun v => (H (v : ℂ)).re) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with v hv
    have hv' : |v| < R := by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hv
    rw [hreal v hv', Complex.ofReal_re]
  have hseries : p.compContinuousLinearMap L = qR :=
    hpL.eq_formalMultilinearSeries_of_eventually hqR heq
  have hpsum : (p.compContinuousLinearMap L).partialSum k t = p.partialSum k (t • u) := by
    rfl
  have hqsum : qR.partialSum k t = (q.partialSum k (t : ℂ)).re := by
    change (∑ j ∈ Finset.range k, (q j (fun _ => (t : ℂ))).re) =
      (∑ j ∈ Finset.range k, q j (fun _ => (t : ℂ))).re
    rw [Complex.re_sum]
  rw [← hpsum, hseries, hqsum]

/-- Actual uniformly bounded holomorphic line extensions give a
uniform remainder for the actual real multivariate Taylor series.
No operator-norm estimates for higher multilinear derivatives are
assumed. -/
theorem norm_sub_partialSum_le_of_bounded_line_extensions
    {f : V → ℝ} {p : FormalMultilinearSeries ℝ V ℝ} {x : V}
    (hp : HasFPowerSeriesAt f p x) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hline : ∀ u : V, ‖u‖ ≤ 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (closedBall 0 R) ∧
      (∀ z ∈ sphere (0 : ℂ) R, ‖H z‖ ≤ M) ∧
      ∀ t : ℝ, |t| < R → H (t : ℂ) = (f (x + t • u) : ℂ))
    (k : ℕ) {h : V} (hh : ‖h‖ ≤ R / 2) :
    ‖f (x + h) - p.partialSum k h‖ ≤ (2 * M * R⁻¹ ^ k) * ‖h‖ ^ k := by
  let u := ‖h‖⁻¹ • h
  have hu : ‖u‖ ≤ 1 := by
    by_cases hz : h = 0
    · simp [u, hz]
    · simp [u, norm_smul, norm_inv, norm_ne_zero_iff.mpr hz]
  have hscale : ‖h‖ • u = h := by
    by_cases hz : h = 0
    · simp [u, hz]
    · simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
  obtain ⟨H, hH, hbound, hreal⟩ := hline u hu
  have hpsum := partialSum_eq_re_cauchy_of_real_extension hp hu hR hH hreal k ‖h‖
  rw [hscale] at hpsum
  have htR : |‖h‖| < R := by rw [abs_of_nonneg (norm_nonneg h)]; linarith
  have hHt : H (‖h‖ : ℂ) = (f (x + h) : ℂ) := by
    simpa only [hscale] using hreal ‖h‖ htR
  have htail := norm_sub_cauchy_partialSum_le hR hM hH hbound
    (t := (‖h‖ : ℂ)) (by simpa using hh) k
  calc
    ‖f (x + h) - p.partialSum k h‖ ≤
        ‖H (‖h‖ : ℂ) - (cauchyPowerSeries H 0 R).partialSum k (‖h‖ : ℂ)‖ := by
      rw [hpsum]
      simpa only [Complex.sub_re, hHt, Complex.ofReal_re, Real.norm_eq_abs] using
        Complex.abs_re_le_norm (H (‖h‖ : ℂ) - (cauchyPowerSeries H 0 R).partialSum k (‖h‖ : ℂ))
    _ ≤ (2 * M * R⁻¹ ^ k) * ‖h‖ ^ k := by simpa using htail

end RealDirections

end

end SedenionicHopf.AnalyticMetricDeficit
