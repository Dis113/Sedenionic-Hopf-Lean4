import SedenionicHopf.EllipticPeriods
import SedenionicHopf.PeriodicCapacity
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The metric of the elliptic theta map

Multiplication by a common entire factor converts the Gaussian in the
imaginary coordinate to the isotropic Gaussian of PeriodicPotential.
The resulting projective curve has the original periods. We compute
its actual Fubini--Study density on the complex plane and pull it back
to the one-coordinate Euclidean space used to define capacity.
-/

namespace SedenionicHopf.EllipticThetaMetric

open EuclideanWirtinger EllipticThetaSections FubiniStudyMetric
  PeriodicPotential DirectionalFubiniStudy Set
open scoped Real

noncomputable section

def gauge (d : ℕ) (τ z : ℂ) : ℂ :=
  (↑(√(√(2 * τ.im / d))) : ℂ) * Complex.exp (↑(π * (d / τ.im : ℝ) / 2) * z ^ 2)

def sections (d : ℕ) (τ z : ℂ) : Source d :=
  (WithLp.equiv 2 (Fin d → ℂ)).symm (fun j => theta d j τ z)

def lift (d : ℕ) (τ z : ℂ) : Source d := gauge d τ z • sections d τ z

def euclideanLift (d : ℕ) (τ : ℂ) (x : Source 1) : Source d := lift d τ (x 0)

variable {d : ℕ} {τ : ℂ}

theorem differentiable_lift (d : ℕ) (hτ : 0 < τ.im) :
    Differentiable ℂ (lift d τ) := by
  have hs : Differentiable ℂ (sections d τ) :=
    (differentiable_piLp 2).mpr fun j => differentiable_theta j hτ
  exact Differentiable.smul (by unfold gauge; fun_prop) hs

theorem gauge_ne_zero (hd : 0 < d) (hτ : 0 < τ.im) (z : ℂ) : gauge d τ z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)

theorem lift_ne_zero (hd : 0 < d) (hτ : 0 < τ.im) {z : ℂ} (h : 0 < diagonal d τ z) :
    lift d τ z ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne_zero_of_diagonal_pos h
  refine smul_ne_zero (gauge_ne_zero hd hτ z) ?_
  intro he
  exact hj (congrArg (fun v : Source d => v j) he)

theorem weighted_norm (d : ℕ) (τ : ℂ) (z : ℂ) :
    ‖lift d τ z‖ ^ 2 * Real.exp (-(π * (d / τ.im : ℝ) * ‖z‖ ^ 2)) = diagonal d τ z := by
  have he : 2 * ((↑(π * (d / τ.im : ℝ) / 2) : ℂ) * z ^ 2).re +
      -(π * (d / τ.im : ℝ) * ‖z‖ ^ 2) = -2 * π * d * z.im ^ 2 / τ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq z, Complex.mul_re]
    ring
  have hn : ‖sections d τ z‖ ^ 2 = ∑ j : Fin d, ‖theta d j τ z‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ (sections d τ z)
  unfold lift gauge EllipticThetaSections.diagonal
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _), hn, ← Real.exp_nat_mul,
    mul_right_comm _ (∑ j : Fin d, ‖theta d j τ z‖ ^ 2), mul_assoc (Real.sqrt _),
    ← Real.exp_add]
  norm_num only [Nat.cast_ofNat]
  rw [he]

theorem log_diagonal (d : ℕ) (τ : ℂ) (hpos : ∀ z, 0 < diagonal d τ z) (z : ℂ) :
    Real.log (diagonal d τ z) =
      Real.log (‖lift d τ z‖ ^ 2) - π * (d / τ.im : ℝ) * ‖z‖ ^ 2 := by
  have hn : ‖lift d τ z‖ ^ 2 ≠ 0 := by
    intro h
    have := weighted_norm d τ z
    rw [h, zero_mul] at this
    exact (hpos z).ne this
  rw [← weighted_norm d τ z, Real.log_mul hn (Real.exp_pos _).ne', Real.log_exp,
    sub_eq_add_neg]

theorem density (hd : 0 < d) (hτ : 0 < τ.im) (hpos : ∀ z, 0 < diagonal d τ z) (z : ℂ) :
    metricDensity (lift d τ) z = (d : ℝ) / τ.im +
      ComplexHarmonic.laplacian (fun w => Real.log (diagonal d τ w)) z / (4 * π) := by
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn
    isOpen_univ (differentiable_lift d hτ).differentiableOn
  have hl := contDiffOn_univ.mp (FubiniStudyHessian.contDiffOn_log_norm_sq ha
    (fun w _ => lift_ne_zero hd hτ (hpos w)))
  simp_rw [log_diagonal d τ hpos]
  rw [LaplacianCalculus.laplacian_sub_cmul_norm_sq hl.contDiffAt]
  unfold metricDensity FubiniStudyPotential.potential
  field_simp [Real.pi_ne_zero]
  ring

theorem norm_coordinate (u : Source 1) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

theorem differentiable_euclideanLift (d : ℕ) (hτ : 0 < τ.im) :
    Differentiable ℂ (euclideanLift d τ) :=
  (differentiable_lift d hτ).comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 => ℂ) 0).differentiable

theorem periodic_error (d : ℕ) (hτ : 0 < τ.im) (hpos : ∀ z, 0 < diagonal d τ z) :
    HasCompactCell (error (d / τ.im : ℝ) (euclideanLift d τ)) := by
  have he (x : Source 1) : error (d / τ.im : ℝ) (euclideanLift d τ) x =
      Real.log (diagonal d τ (x 0)) := by
    rw [error, norm_coordinate, log_diagonal d τ hpos]
    rfl
  obtain ⟨K, hK, hk⟩ := EllipticPeriods.compact_cell hτ (v := diagonal d τ)
    (diagonal_add_one d τ) (diagonal_add_tau d hτ)
  let e : ℂ → Source 1 := fun z => EuclideanSpace.single 0 z
  have hc : Continuous e := by
    apply Differentiable.continuous (𝕜 := ℂ)
    apply (differentiable_piLp 2).mpr
    intro j
    fin_cases j
    simp [e, differentiable_id]
  refine ⟨e '' K, hK.image hc, fun x => ?_⟩
  obtain ⟨y, hy, ht⟩ := hk (x 0)
  refine ⟨e y, ⟨y, hy, rfl⟩, fun z => ?_⟩
  rw [he, he]
  simp [e, ht (z 0)]

theorem directional_eq (hd : 0 < d) (hτ : 0 < τ.im) (hpos : ∀ z, 0 < diagonal d τ z)
    (x u : Source 1) :
    directionalMetric (euclideanLift d τ) x u = metricDensity (lift d τ) (x 0) * ‖u‖ ^ 2 := by
  have h := differentiable_lift d hτ
  have hproj := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 => ℂ) 0).hasFDerivAt (x := x)
  have hder : fderiv ℂ (euclideanLift d τ) x u = u 0 • deriv (lift d τ) (x 0) := by
    have he := ((h (x 0)).hasFDerivAt.comp x hproj).fderiv
    change fderiv ℂ (lift d τ ∘ PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 1 => ℂ) 0) x u = _
    rw [he, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    rfl
  rw [directionalMetric, hder, metricDensity_eq_gram isOpen_univ h.differentiableOn (mem_univ _)
    (lift_ne_zero hd hτ (hpos _)), norm_coordinate]
  simp only [euclideanLift, inner_smul_right, norm_smul, norm_mul, mul_pow]
  ring

/-- A common translation factor disappears after projectivization.
Rescaling the argument by s divides the period by s. -/
theorem rescaled_period (hd : 0 < d) (hτ : 0 < τ.im)
    (h0 : ∀ x, euclideanLift d τ x ≠ 0) {s : ℝ} (hs : s ≠ 0)
    {a : ℂ} (ha : ∀ z, ∃ b : ℂ, ∀ j : Fin d, theta d j τ (z + a) = b * theta d j τ z) :
    Function.Periodic
      (project (fun x => euclideanLift d τ (s • x)) (fun x => h0 (s • x)))
      (s⁻¹ • EuclideanSpace.single 0 a) := by
  intro x
  obtain ⟨b, hb⟩ := ha ((s • x) 0)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(gauge d τ ((s • x) 0 + a) * b) / gauge d τ ((s • x) 0), ?_⟩
  dsimp only
  rw [smul_add, smul_inv_smul₀ hs]
  have he : (s • x + EuclideanSpace.single 0 a : Source 1) 0 = (s • x) 0 + a := by simp
  unfold euclideanLift lift
  rw [he, smul_smul, div_mul_cancel₀ _ (gauge_ne_zero hd hτ _), mul_smul]
  congr 1
  ext j
  exact (hb j).symm

theorem periods (hd : 0 < d) (hτ : 0 < τ.im) (h0 : ∀ x, euclideanLift d τ x ≠ 0)
    {s : ℝ} (hs : s ≠ 0) :
    let f := project (fun x => euclideanLift d τ (s • x)) (fun x => h0 (s • x))
    Function.Periodic f (s⁻¹ • EuclideanSpace.single 0 (1 : ℂ)) ∧
      Function.Periodic f (s⁻¹ • EuclideanSpace.single 0 τ) := by
  constructor
  · exact rescaled_period hd hτ h0 hs (fun z => ⟨1, fun j => by simp [theta_add_one]⟩)
  · exact rescaled_period hd hτ h0 hs (fun z => ⟨multiplier d τ z, fun j => theta_add_tau j τ z⟩)

end
end SedenionicHopf.EllipticThetaMetric
