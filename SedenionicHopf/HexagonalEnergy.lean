import SedenionicHopf.HexagonalMoments
import SedenionicHopf.HexagonalNormalization
import SedenionicHopf.ComplexHarmonic

/-!
# The actual logarithmic Laplacian of the hexagonal series in Proposition 20.7

This computes the second real Fréchet derivatives in the directions `1` and
`I`, including the change of phases from Cartesian coordinates. It controls
the normalized density, its supremum and the reciprocal of that supremum.
-/

namespace SedenionicHopf.HexagonalEnergy

open Real Filter HexagonalShell HexagonalTail HexagonalMoments HexagonalNormalization
open ComplexHarmonic
open scoped Topology

noncomputable section

def phaseA (d : ℕ) (z : ℂ) : ℝ := 2 * π * d * (z.re - 1 / 2 * z.im / t0)

def phaseB (d : ℕ) (z : ℂ) : ℝ := 2 * π * d * (z.im / t0)

/-- Real Fourier series of the normalized diagonal at the physical point z. -/
def diagonal (d : ℕ) (z : ℂ) : ℝ := series d (π * d / √3) (phaseA d z) (phaseB d z)

/-- The planar energy expression in terms of the diagonal. -/
def energy (d : ℕ) (z : ℂ) : ℝ :=
  (d : ℝ) / t0 + laplacian (fun w => log (diagonal d w)) z / (4 * π)

theorem phase_surjective {d : ℕ} (hd : 0 < d) (a b : ℝ) :
    ∃ z, phaseA d z = a ∧ phaseB d z = b := by
  refine ⟨⟨(a + b / 2) / (2 * π * d), t0 * b / (2 * π * d)⟩, ?_, ?_⟩ <;>
    have ht := t0_pos
  · simp only [phaseA]; field_simp; ring
  · simp only [phaseB]; field_simp; ring

private def P (d : ℕ) : ℂ →L[ℝ] ℝ :=
  (2 * π * d) • (Complex.reCLM - ((1 / 2 : ℝ) / t0) • Complex.imCLM)

private def Q (d : ℕ) : ℂ →L[ℝ] ℝ :=
  (2 * π * d / t0) • Complex.imCLM

private theorem P_apply (d : ℕ) (z : ℂ) : P d z = phaseA d z := by
  simp only [P, phaseA, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private theorem Q_apply (d : ℕ) (z : ℂ) : Q d z = phaseB d z := by
  simp [Q, phaseB]
  ring

private def M (d i j : ℕ) (z : ℂ) : ℝ := moment d (π * d / √3) i j (phaseA d z) (phaseB d z)

private theorem M_deriv {d : ℕ} (hd : 0 < d) (i j : ℕ) (z : ℂ) :
    HasFDerivAt (M d i j)
      (M d (i+1) j z • P d + M d i (j+1) z • Q d) z := by
  simpa only [M, P_apply, Q_apply] using moment_deriv d
    (show 0 < π * d / √3 by positivity) i j (P d) (Q d) z

private theorem log_hessian {u x y : ℂ → ℝ} (p q : ℂ →L[ℝ] ℝ)
    (hu : ∀ z, u z ≠ 0)
    (h : ∀ z, HasFDerivAt u (x z • p + y z • q) z)
    {z : ℂ} {xx xy yy : ℝ}
    (hx : HasFDerivAt x (xx • p + xy • q) z)
    (hy : HasFDerivAt y (xy • p + yy • q) z) (w : ℂ) :
    fderiv ℝ (fderiv ℝ (fun v => log (u v))) z w w =
      (xx * (p w)^2 + 2 * xy * p w * q w + yy * (q w)^2) / u z -
      (x z * p w + y z * q w)^2 / (u z)^2 := by
  have he : fderiv ℝ (fun v => log (u v)) =
      fun v => (u v)⁻¹ • (x v • p + y v • q) := funext fun v => ((h v).log (hu v)).fderiv
  have hi := (hasDerivAt_inv (hu z)).comp_hasFDerivAt z (h z)
  have hs := hi.smul ((hx.smul_const p).add (hy.smul_const q))
  simp only [Function.comp_def] at hs
  rw [he, hs.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private theorem change_of_phases (c u x y xx xy yy : ℝ) :
    ((xx * c^2 + 2 * xy * c * 0 + yy * 0^2) / u - (x * c + y * 0)^2 / u^2) +
      ((xx * (c * (-(1 / 2) / t0))^2 + 2 * xy * (c * (-(1 / 2) / t0)) * (c / t0) +
        yy * (c / t0)^2) / u - (x * (c * (-(1 / 2) / t0)) + y * (c / t0))^2 / u^2) =
      (c / t0)^2 * ((xx - xy + yy) / u - (x^2 - x * y + y^2) / u^2) := by
  have ht := t0_pos
  have he : t0 ^ 2 = 3 / 4 := by
    rw [t0, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hc : c^2 = (c / t0)^2 * (3/4) := by
    rw [div_pow, ← he, div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  simp only [mul_zero, add_zero]
  rw [mul_pow x c, hc]
  ring

private theorem laplacian_eq {d : ℕ} (hd : 0 < d)
    (hu : ∀ z, diagonal d z ≠ 0) (z : ℂ) :
    laplacian (fun v => log (diagonal d v)) z = (2 * π * d / t0)^2 *
      ((M d 2 0 z - M d 1 1 z + M d 0 2 z) / diagonal d z -
      (M d 1 0 z ^ 2 - M d 1 0 z * M d 0 1 z + M d 0 1 z ^ 2) / diagonal d z ^ 2) := by
  have h0 : ∀ w, HasFDerivAt (diagonal d) (M d 1 0 w • P d + M d 0 1 w • Q d) w := by
    intro w
    rw [show diagonal d = M d 0 0 by funext v; exact (moment_zero_zero _ _ _ _).symm]
    exact M_deriv hd 0 0 w
  have h := log_hessian (P d) (Q d) hu h0 (M_deriv hd 1 0 z) (M_deriv hd 0 1 z)
  have hP : P d Complex.I = 2 * π * d * (-(1 / 2) / t0) := by
    simp only [P_apply, phaseA, Complex.I_re, Complex.I_im, mul_one, zero_sub, neg_div]
  have hQ : Q d Complex.I = 2 * π * d / t0 := by simp [Q]
  have hp1 : P d 1 = 2 * π * d := by simp [P_apply, phaseA]
  have hq1 : Q d 1 = 0 := by simp [Q_apply, phaseB]
  rw [laplacian, h 1, h Complex.I, hP, hQ, hp1, hq1]
  exact change_of_phases _ _ _ _ _ _ _

private theorem exponent_eventually : ∀ᶠ d : ℕ in atTop, 1 ≤ π * d / √3 := by
  have ht : Tendsto (fun d : ℕ => π * d / √3) atTop atTop := by
    simpa only [div_mul_eq_mul_div] using
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < π / √3 by positivity))
  exact ht.eventually (eventually_ge_atTop _)

private theorem exp_eq (d : ℕ) : exp (-(π * d / √3)) = r d := by
  rw [r, neg_mul, neg_div]

theorem eventually_diagonal : ∀ᶠ d : ℕ in atTop, ∀ z : ℂ, |diagonal d z - 1| ≤ 1 / 2 := by
  have ht : Tendsto (fun d => (6 + tailConst 0 0) * r d) atTop (𝓝 0) := by
    simpa using r_tendsto_zero.const_mul (6 + tailConst 0 0)
  filter_upwards [exponent_eventually, ht.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))] with d hd h z
  have h₁ := series_one_le d hd (phaseA d z) (phaseB d z)
  rw [exp_eq] at h₁
  exact h₁.trans h.le

private theorem scale_error {D C L h r : ℝ} (hD : 0 < D)
    (hL : |L + 2 * r * h| ≤ 32 * C ^ 2 * r ^ 2) :
    |(D / t0 + (2 * π * D / t0)^2 * L / (4 * π)) / (D / t0) -
      (1 - 2 * π * D / t0 * r * h)| ≤ (π / t0 * (32 * C ^ 2)) * D * r ^ 2 := by
  have ht := t0_pos
  have he : (D / t0 + (2 * π * D / t0)^2 * L / (4 * π)) / (D / t0) -
      (1 - 2 * π * D / t0 * r * h) = π * D / t0 * (L + 2 * r * h) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (show 0 < π * D / t0 by positivity)]
  refine (mul_le_mul_of_nonneg_left hL (show 0 ≤ π * D / t0 by positivity)).trans_eq ?_
  ring

/-- A uniform first-order expansion in the physical coordinate on the plane. -/
theorem energy_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ z : ℂ,
      |energy d z / ((d : ℝ) / t0) -
        (1 - 2 * π * d / t0 * r d * H d (phaseA d z) (phaseB d z))| ≤ C * d * r d ^ 2 := by
  let C := max 1 (max (6 + tailConst 0 0) (max (6 + tailConst 1 0)
    (max (6 + tailConst 0 1) (tailConst 2 0 + tailConst 1 1 + tailConst 0 2))))
  have hC : 1 ≤ C ∧ 6 + tailConst 0 0 ≤ C ∧ 6 + tailConst 1 0 ≤ C ∧
      6 + tailConst 0 1 ≤ C ∧ tailConst 2 0 + tailConst 1 1 + tailConst 0 2 ≤ C := by
    unfold C
    simp only [le_max_iff, le_refl, or_true, true_or, and_self]
  have ht := t0_pos
  refine ⟨π / t0 * (32 * C ^ 2), by positivity, ?_⟩
  filter_upwards [exponent_eventually, eventually_diagonal, eventually_gt_atTop (0 : ℕ),
    r_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)] with d ha hu hd hr1 z
  have hu' (w : ℂ) : 1 / 2 ≤ diagonal d w := by linarith only [(abs_le.mp (hu w)).1]
  have hne (w : ℂ) : diagonal d w ≠ 0 := by linarith only [hu' w]
  have he := series_one_le d ha (phaseA d z) (phaseB d z)
  have hx := moment_le d ha 1 0 (by decide) (phaseA d z) (phaseB d z)
  have hy := moment_le d ha 0 1 (by decide) (phaseA d z) (phaseB d z)
  have hl := moment_trace_le d ha (phaseA d z) (phaseB d z)
  rw [exp_eq] at he hx hy hl
  have hr := (r_pos d).le
  rw [energy, laplacian_eq hd hne]
  apply scale_error (C := C) (by positivity)
  exact log_error_bound hC.1 hr hr1.le (hu' z)
    (he.trans (mul_le_mul_of_nonneg_right hC.2.1 hr))
    (hx.trans (mul_le_mul_of_nonneg_right hC.2.2.1 hr))
    (hy.trans (mul_le_mul_of_nonneg_right hC.2.2.2.1 hr))
    (hl.trans (mul_le_mul_of_nonneg_right hC.2.2.2.2 (pow_nonneg hr 3))) (abs_H_le _ _ _)

theorem eventually_bddAbove :
    ∀ᶠ d : ℕ in atTop, BddAbove (Set.range (fun z => energy d z / ((d : ℝ) / t0))) := by
  obtain ⟨C, _, hC⟩ := energy_expansion
  filter_upwards [hC] with d hd
  refine ⟨1 + coefficient d * d * r d + C * d * r d ^ 2, Set.forall_mem_range.mpr ?_⟩
  intro z
  have hr := r_pos d
  have h := mul_le_mul_of_nonneg_right (sharp_le d (phaseA d z) (phaseB d z))
    (show 0 ≤ (d : ℝ) * r d by positivity)
  have he := (abs_le.mp (hd z)).2
  simp only [div_eq_mul_inv] at he h ⊢
  linarith only [h, he]

/-- The reciprocal of the supremum of the normalized density has precisely
the parity-dependent coefficient in Proposition 20.7. -/
theorem normalized_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
      1 / 2 ≤ (⨆ z, energy d z / ((d : ℝ) / t0)) ∧
      |(⨆ z, energy d z / ((d : ℝ) / t0))⁻¹ - (1 - coefficient d * d * r d)| ≤
        C * d ^ 2 * r d ^ 2 := by
  obtain ⟨C, hC, he⟩ := energy_expansion
  refine ⟨2 * C + (4 * √3 * π)^2, by positivity, ?_⟩
  exact eventually_normalized_error (A := phaseA) (B := phaseB)
    (E := fun d z => energy d z / ((d : ℝ) / t0))
    ((eventually_gt_atTop (0 : ℕ)).mono fun _ hd => phase_surjective hd) hC he

end

end SedenionicHopf.HexagonalEnergy
