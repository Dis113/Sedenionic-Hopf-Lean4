import SedenionicHopf.BallDerivative
import SedenionicHopf.CapacityMonotone

/-!
# Mean energy from a periodic logarithmic norm error

We use an isotropic gauge. A compact set of representatives for translates of
the error suffices. In particular there is no assumption about an integral
over a fundamental domain, nor any limiting or uniform averaging hypothesis.
-/

namespace SedenionicHopf.PeriodicPotential

open MeasureTheory Metric Set Filter EuclideanWirtinger
open FubiniStudyHessian DirectionalFubiniStudy HermitianTraceBound
open BallAverages ProjectiveMetric ProjectiveCapacity UniformProjectiveChart
open scoped Topology Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

/-- Every translate of the function is represented by a point of a compact set. -/
def HasCompactCell (v : Source n → ℝ) : Prop :=
  ∃ K : Set (Source n), IsCompact K ∧ ∀ x, ∃ y ∈ K, ∀ z, v (x + z) = v (y + z)

theorem gradient_bound {v : Source n → ℝ} (hv : ContDiff ℝ 2 v) (hc : HasCompactCell v) :
    ∃ M : ℝ, ∀ x, ‖fderiv ℝ v x‖ ≤ M := by
  obtain ⟨K, hK, h⟩ := hc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hv.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := h x
  have he' := congrArg (fun w : Source n → ℝ => fderiv ℝ w 0) (funext he)
  simp only [fderiv_comp_add_left, add_zero] at he'
  exact he' ▸ hM y hy

/-- The real logarithmic error for the flat metric of strength q. -/
def error (q : ℝ) (F : Source n → Source d) (x : Source n) : ℝ :=
  Real.log (‖F x‖ ^ 2) - π * q * ‖x‖ ^ 2

variable {F : Source n → Source d} {q : ℝ}

theorem smooth_error (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0) (q : ℝ) :
    ContDiff ℝ 2 (error q F) := by
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn
    isOpen_univ hF.differentiableOn
  exact contDiffOn_univ.mp ((contDiffOn_log_norm_sq ha (fun x _ => h0 x)).sub
    (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn))

/-- The sum of the two second directional derivatives on the complex line. -/
def lineTrace (v : Source n → ℝ) (u x : Source n) : ℝ :=
  fderiv ℝ (fderiv ℝ v) x u u +
    fderiv ℝ (fderiv ℝ v) x (Complex.I • u) (Complex.I • u)

theorem lineTrace_error (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0)
    (q : ℝ) (u x : Source n) :
    lineTrace (error q F) u x = 4 * π * (directionalMetric F x u - q * ‖u‖ ^ 2) := by
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn
    isOpen_univ hF.differentiableOn
  have hγ := (show ContDiff ℂ 2 (fun ζ : ℂ => x + ζ • u) from
    contDiff_const.add (contDiff_id.smul contDiff_const)).restrict_scalars ℝ
  have hl := (contDiffOn_univ.mp (contDiffOn_log_norm_sq ha (fun y _ => h0 y))).comp hγ
  have hn := (contDiff_norm_sq ℝ).comp hγ
  simp only [Function.comp_def] at hl hn
  have hm := metricDensity_line_eq isOpen_univ hF.differentiableOn (mem_univ x) (h0 x) u
  unfold FubiniStudyMetric.metricDensity FubiniStudyPotential.potential at hm
  rw [div_eq_iff (by positivity : 4 * π ≠ 0)] at hm
  unfold lineTrace
  rw [← laplacian_affine_line isOpen_univ (smooth_error hF h0 q).contDiffOn (mem_univ x)]
  unfold error
  rw [LaplacianCalculus.laplacian_sub hl.contDiffAt (contDiffAt_const.mul hn.contDiffAt),
    LaplacianCalculus.laplacian_const_mul hn.contDiffAt, laplacian_affine_norm_sq, hm]
  ring

private theorem integrable_ball {g : Source n → ℝ} (hg : Continuous g) (c : Source n) (R : ℝ) :
    IntegrableOn g (ball c R) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

private theorem second_continuous {v : Source n → ℝ} (hv : ContDiff ℝ 2 v) (u : Source n) :
    Continuous (fun x => fderiv ℝ (fderiv ℝ v) x u u) :=
  (((hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl).clm_apply
    continuous_const).clm_apply continuous_const

variable [NeZero n]

private theorem second_bound {v : Source n → ℝ} (hv : ContDiff ℝ 2 v) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ v x‖ ≤ M) (c u : Source n) (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) :
    |∫ x in ball c R, fderiv ℝ (fderiv ℝ v) x u u| ≤
      2 * M * volume.real (ball c R) * ((Module.finrank ℝ (Source n) : ℝ) / R) := by
  have hd := hv.fderiv_right (m := 1) (by norm_num)
  have hb (x : Source n) : ‖fderiv ℝ v x u‖ ≤ M := by
    simpa [hu] using (fderiv ℝ v x).le_of_opNorm_le (hM x) u
  have he (x : Source n) : fderiv ℝ (fun y => fderiv ℝ v y u) x u =
      fderiv ℝ (fderiv ℝ v) x u u := by
    rw [((hd.differentiable le_rfl x).hasFDerivAt.clm_apply
      (hasFDerivAt_const u x)).fderiv]
    simp
  simpa only [he, hu, mul_one] using
    BallDerivative.integral_fderiv_le (hd.clm_apply contDiff_const) hb c u hR

theorem lineTrace_bound {v : Source n → ℝ} (hv : ContDiff ℝ 2 v) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ v x‖ ≤ M) (c u : Source n) (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) :
    |∫ x in ball c R, lineTrace v u x| ≤
      4 * M * volume.real (ball c R) * ((Module.finrank ℝ (Source n) : ℝ) / R) := by
  unfold lineTrace
  rw [integral_add (integrable_ball (second_continuous hv u) c R)
    (integrable_ball (second_continuous hv (Complex.I • u)) c R)]
  refine (abs_add_le _ _).trans ((add_le_add (second_bound hv hM c u hu hR)
    (second_bound hv hM c (Complex.I • u) (by simp [norm_smul, hu]) hR)).trans ?_)
  exact le_of_eq (by ring)

/-- Uniform finite-radius error for the normalized trace of the actual metric. -/
theorem mean_bound (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ (error q F) x‖ ≤ M) (c : Source n) {R : ℝ} (hR : 0 < R) :
    |(∫ x in ball c R, energyDensity F x) / volume.real (ball c R) - q| ≤
      M * Module.finrank ℝ (Source n) / π / R := by
  let e : Fin n → Source n := fun j => EuclideanSpace.single j 1
  have he (j : Fin n) : ‖e j‖ = 1 := by simp [e]
  let v := error q F
  have hv := smooth_error hF h0 q
  let T (j : Fin n) := lineTrace v (e j)
  have hi (j : Fin n) : IntegrableOn (T j) (ball c R) :=
    integrable_ball ((second_continuous hv (e j)).add
      (second_continuous hv (Complex.I • e j))) c R
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp := Real.pi_pos
  have hvol := volume_real_ball_pos c hR
  have hsum (x : Source n) : energyDensity F x = q + (∑ j, T j x) / (4 * π * n) := by
    simp only [T, v, lineTrace_error hF h0, he, one_pow, mul_one, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold energyDensity
    dsimp [e]
    field_simp
    ring
  have ht : |∑ j, ∫ x in ball c R, T j x| ≤
      n * (4 * M * volume.real (ball c R) * ((Module.finrank ℝ (Source n) : ℝ) / R)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => lineTrace_bound hv hM c (e j) (he j) hR))
  have hi' : IntegrableOn (fun x => ∑ j, T j x) (ball c R) :=
    integrable_finset_sum _ (fun j _ => hi j)
  simp_rw [hsum]
  rw [integral_add (integrableOn_const.2 (Or.inr measure_ball_lt_top)) (hi'.div_const _),
    setIntegral_const, smul_eq_mul, integral_div, integral_finset_sum _ (fun j _ => hi j),
    add_div, mul_div_cancel_left₀ _ hvol.ne', add_sub_cancel_left,
    abs_div, abs_div, abs_of_pos hvol, abs_of_pos (by positivity : 0 < 4 * π * n)]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht
    (by positivity)) hvol.le).trans (le_of_eq ?_)
  field_simp
  ring

/-- A nonvanishing global lift represents an actual projective map. -/
def project (F : Source n → Source d) (h0 : ∀ x, F x ≠ 0) (x : Source n) :
    Projectivization ℂ (Source d) := Projectivization.mk ℂ (F x) (h0 x)

/-- The supremum over centers converges to the curvature of the quadratic part. -/
theorem mean_limit (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0)
    (hc : HasCompactCell (error q F)) :
    Tendsto (maximalAverage (project F h0)) atTop (𝓝 q) := by
  obtain ⟨M, hM⟩ := gradient_bound (smooth_error hF h0 q) hc
  have he : energy (project F h0) = energyDensity F := by
    funext x
    rw [energy, projectiveDeficit_eq_of_lift (f := project F h0) (F := F) isOpen_univ (mem_univ x)
      hF.differentiableOn (fun y _ => h0 y) (fun _ _ => rfl), sub_sub_cancel]
  let C := M * Module.finrank ℝ (Source n) / π
  have hlim : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul C
  have ha : ∀ᶠ R : ℝ in atTop,
      q - C / R ≤ maximalAverage (project F h0) R ∧
      maximalAverage (project F h0) R ≤ q + C / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [maximalAverage, he]
    let A := fun c => (∫ x in ball c R, energyDensity F x) / volume.real (ball c R)
    have h (c : Source n) : |A c - q| ≤ C / R := mean_bound hF h0 hM c hR
    have hu (c : Source n) : A c ≤ q + C / R := by linarith [(abs_le.mp (h c)).2]
    have hb : BddAbove (range A) := ⟨_, forall_mem_range.mpr hu⟩
    exact ⟨le_trans (show q - C / R ≤ A 0 by linarith [(abs_le.mp (h 0)).1])
      (le_ciSup hb 0), ciSup_le hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds (x := q) |>.sub hlim)
    (by simpa using tendsto_const_nhds (x := q) |>.add hlim)
    (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)

end
end SedenionicHopf.PeriodicPotential
