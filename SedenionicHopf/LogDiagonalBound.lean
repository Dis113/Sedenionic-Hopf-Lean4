import SedenionicHopf.PeriodicPotential

/-!
# A one-sided logarithmic Hessian estimate for Proposition 20.6

The square of the first derivative in the logarithmic correction has
nonpositive sign. A lower bound for the diagonal and an upper bound on
its second derivative therefore suffice for the Brody rescaling.
-/

namespace SedenionicHopf.LogDiagonalBound

open Real Filter EuclideanWirtinger PeriodicPotential DirectionalFubiniStudy
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional second derivative of a logarithm at a nonzero value. -/
theorem log_second {v : E → ℝ} (hv : ContDiff ℝ 2 v) {x : E} (hx : v x ≠ 0) (w : E) :
    fderiv ℝ (fderiv ℝ (fun y => log (v y))) x w w =
      fderiv ℝ (fderiv ℝ v) x w w / v x - (fderiv ℝ v x w)^2 / (v x)^2 := by
  have hd := hv.differentiable (by norm_num)
  have hd' := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : fderiv ℝ (fun y => log (v y)) =ᶠ[𝓝 x]
      (fun y => (v y)⁻¹ • fderiv ℝ v y) := by
    filter_upwards [hv.continuous.continuousAt.eventually_ne hx] with y hy
    exact ((hd y).hasFDerivAt.log hy).fderiv
  have hi := (hasDerivAt_inv hx).comp_hasFDerivAt x (hd x).hasFDerivAt
  simp only [Function.comp_def] at hi
  rw [he.fderiv_eq, (hi.smul (hd' x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Only a one-sided bound for the unlogged second derivative is needed. -/
theorem log_second_le {v : E → ℝ} (hv : ContDiff ℝ 2 v) {x w : E} (hx : 1 / 2 ≤ v x)
    {B : ℝ} (hB : 0 ≤ B) (hw : fderiv ℝ (fderiv ℝ v) x w w ≤ B) :
    fderiv ℝ (fderiv ℝ (fun y => log (v y))) x w w ≤ 2 * B := by
  have hpos : 0 < v x := by linarith
  rw [log_second hv hpos.ne']
  refine (sub_le_self _ (by positivity)).trans ((div_le_iff₀ hpos).mpr ?_)
  linarith only [hw, mul_le_mul_of_nonneg_left hx hB]

variable {n d : ℕ} {q M : ℝ} {v : Source n → ℝ} {F : Source n → Source d} {x : Source n}

theorem lineTrace_le (hv : ContDiff ℝ 2 v) (hx : 1 / 2 ≤ v x)
    (hM : ∀ w, |fderiv ℝ (fderiv ℝ v) x w w| ≤ M * ‖w‖^2) (u : Source n) :
    lineTrace (fun y => log (v y)) u x ≤ 4 * M * ‖u‖^2 := by
  have h (w : Source n) := log_second_le hv hx ((abs_nonneg _).trans (hM w))
    ((le_abs_self _).trans (hM w))
  unfold lineTrace
  refine (add_le_add (h u) (h (Complex.I • u))).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  ring

/-- The upper metric bound for a holomorphic lift with a positive diagonal. -/
theorem directionalMetric_le (hF : Differentiable ℂ F) (h0 : ∀ y, F y ≠ 0)
    (hv : ContDiff ℝ 2 v) (he : ∀ y, error q F y = log (v y)) (hx : 1 / 2 ≤ v x)
    (hM : ∀ w, |fderiv ℝ (fderiv ℝ v) x w w| ≤ M * ‖w‖^2) (u : Source n) :
    directionalMetric F x u ≤ (q + M / π) * ‖u‖^2 := by
  have h := lineTrace_le hv hx hM u
  rw [← funext he, lineTrace_error hF h0] at h
  rw [add_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  linarith only [h]

end

end SedenionicHopf.LogDiagonalBound
