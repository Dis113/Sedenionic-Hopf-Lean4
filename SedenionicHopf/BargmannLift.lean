import SedenionicHopf.BargmannIntegral
import SedenionicHopf.ProjectiveProjector
import SedenionicHopf.GaussianLinearSource
import SedenionicHopf.GaussianCorrelationConsequences

/-!
# The Bargmann lift of the actual ball-restricted source

The target norm is the existing Euclidean norm on `EuclideanSpace ℂ (Fin d)`.
The bound is proved by the norm of the vector Bochner integral and has no
factor depending on the target dimension.
-/

namespace SedenionicHopf.BargmannLift

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace BigOperators

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {d : ℕ}

/-- Restriction to the manuscript's input ball. -/
def ballMeasure (T : ℝ) : Measure V := volume.restrict (ball (0 : V) T)

/-- The literal input Gaussian multiplying the lift. -/
def weightedInput (G : V → Fin d → ℂ) (w : V) (j : Fin d) : ℂ :=
  (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ) * G w j

/-- The actual Bargmann integral from the manuscript. -/
def lift (cs : ComplexStructure V) (T : ℝ) (G : V → Fin d → ℂ) : V → Fin d → ℂ :=
  BargmannIntegral.vector cs (ballMeasure T) (weightedInput G)

/-- Coordinates equipped with the Euclidean target norm. -/
def toEuclidean (u : Fin d → ℂ) : EuclideanSpace ℂ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm u

@[simp] theorem toEuclidean_apply (u : Fin d → ℂ) (j : Fin d) : toEuclidean u j = u j := rfl

theorem ae_norm_le_ball (T : ℝ) : ∀ᵐ w ∂(ballMeasure (V := V) T), ‖w‖ ≤ T := by
  filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : V) T))]
    with w hw
  exact (mem_ball_zero_iff.mp hw).le

/-- Componentwise integrability of the actual weighted source. -/
theorem integrable_weightedInput {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (j : Fin d) :
    Integrable (fun w => weightedInput G w j) (ballMeasure T) := by
  apply (hG j).bdd_mul
    (by exact (show Continuous (fun w : V => (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ))
      from by fun_prop).aestronglyMeasurable)
  refine ⟨1, fun w => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Finite coordinate integrability gives the genuine Euclidean-vector Bochner integral. -/
theorem integrable_toEuclidean {μ : Measure V} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) μ) :
    Integrable (fun w => toEuclidean (G w)) μ := by
  classical
  have he : (fun w => toEuclidean (G w)) =
      fun w => ∑ j : Fin d, (G w j) • toEuclidean (Pi.single j (1 : ℂ)) := by
    funext w
    ext j
    change G w j = (∑ i : Fin d, (G w i) • (Pi.single i (1 : ℂ) : Fin d → ℂ)) j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [he]
  exact integrable_finset_sum _ (fun j _ => (hG j).smul_const _)

theorem continuous_lift (cs : ComplexStructure V) {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) :
    Continuous (lift cs T G) := by
  apply BargmannIntegral.continuous_vector cs (integrable_weightedInput hG)
    (T := max T 0) (le_max_right _ _)
  filter_upwards [ae_norm_le_ball (V := V) T] with w hw
  exact hw.trans (le_max_left _ _)

private theorem integrable_vector_integrand (cs : ComplexStructure V) {T : ℝ}
    {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (x : V) :
    Integrable (fun w =>
      (BargmannIntegral.coherent cs x w * (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ)) •
        toEuclidean (G w)) (ballMeasure T) := by
  have hi := integrable_toEuclidean (fun j =>
    BargmannIntegral.integrable_coherent_mul cs (integrable_weightedInput hG j)
      (ae_norm_le_ball T) x)
  convert hi using 1
  funext w
  ext j
  simp [PiLp.smul_apply, weightedInput, mul_assoc]

/-- The coordinate definition agrees with a single Euclidean-vector Bochner integral. -/
theorem toEuclidean_lift_eq_integral (cs : ComplexStructure V) {T : ℝ}
    {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (x : V) :
    toEuclidean (lift cs T G x) =
      ∫ w, (BargmannIntegral.coherent cs x w *
        (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ)) • toEuclidean (G w) ∂ballMeasure T := by
  ext j
  have hi := (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).integral_comp_comm
    (integrable_vector_integrand cs hG x)
  change lift cs T G x j = (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ)
    (∫ w, (BargmannIntegral.coherent cs x w *
      (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ)) • toEuclidean (G w) ∂ballMeasure T)
  rw [← hi]
  simp [lift, BargmannIntegral.vector, BargmannIntegral.scalar, weightedInput,
    PiLp.smul_apply, mul_assoc]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The vector-integrand Gaussian completion, before integration. -/
theorem weighted_integrand_norm (cs : ComplexStructure V) (x w : V) (u : Fin d → ℂ) :
    ‖(BargmannIntegral.coherent cs x w *
      (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ)) • toEuclidean u‖ *
        Real.exp (-Real.pi * ‖x‖ ^ 2 / 2) =
      (‖toEuclidean u‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2)) *
        Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2) := by
  rw [norm_smul, norm_mul, BargmannIntegral.norm_coherent, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ = ‖toEuclidean u‖ * Real.exp
        (Real.pi * ⟪x, w⟫ - Real.pi * ‖w‖ ^ 2 - Real.pi * ‖x‖ ^ 2 / 2) := by
      simp only [sub_eq_add_neg, Real.exp_add]
      ring_nf
    _ = ‖toEuclidean u‖ * Real.exp
        (-Real.pi * ‖w‖ ^ 2 / 2 + -Real.pi * ‖w - x‖ ^ 2 / 2) := by
      rw [norm_sub_sq_real, real_inner_comm w x]
      congr 2
      ring
    _ = _ := by rw [Real.exp_add]; ring

theorem integrable_halfGaussian (x : V) :
    Integrable (fun w : V => Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2)) := by
  have hi := (GaussianLinearSource.integrable_exp_neg_sq_add_norm
    (V := V) (a := Real.pi / 2) (by positivity) 0).comp_sub_right x
  convert hi using 1
  funext w
  congr 1
  ring

theorem integral_halfGaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n) (x : V) :
    (∫ w : V, Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2)) = (2 : ℝ) ^ n := by
  have hshift : (∫ w : V, Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2)) =
      ∫ w : V, Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) :=
    integral_sub_right_eq_self (fun w : V => Real.exp (-Real.pi * ‖w‖ ^ 2 / 2)) x
  rw [hshift]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V)
    (b := Real.pi / 2) (by positivity)
  have he : (Module.finrank ℝ V / 2 : ℝ) = (n : ℝ) := by rw [hdim]; push_cast; ring
  have hb : Real.pi / (Real.pi / 2) = 2 := by field_simp
  rw [he, hb, Real.rpow_natCast] at h
  convert h using 1
  congr 1
  funext w
  congr 1
  ring

/-- The dimension-independent weighted bound for the actual Bargmann lift. -/
theorem weighted_norm_lift_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M) (x : V) :
    ‖toEuclidean (lift cs T G x)‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / 2) ≤
      (2 : ℝ) ^ n * M := by
  let f : V → EuclideanSpace ℂ (Fin d) := fun w =>
    (BargmannIntegral.coherent cs x w * (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ)) •
      toEuclidean (G w)
  have hf : Integrable f (ballMeasure T) := integrable_vector_integrand cs hG x
  have hb := (integrable_halfGaussian (V := V) x).const_mul M
  rw [toEuclidean_lift_eq_integral cs hG x]
  calc
    ‖∫ w, f w ∂ballMeasure T‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / 2) ≤
        (∫ w, ‖f w‖ ∂ballMeasure T) * Real.exp (-Real.pi * ‖x‖ ^ 2 / 2) := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = ∫ w, ‖f w‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / 2) ∂ballMeasure T :=
      (integral_mul_const _ _).symm
    _ ≤ ∫ w, M * Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2) ∂ballMeasure T := by
      apply integral_mono_ae (hf.norm.mul_const _) hb.integrableOn
      filter_upwards [hM] with w hw
      dsimp only [f]
      rw [weighted_integrand_norm]
      exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ ≤ ∫ w, M * Real.exp (-Real.pi * ‖w - x‖ ^ 2 / 2) :=
      setIntegral_le_integral hb (Eventually.of_forall (fun _ => mul_nonneg hM0 (Real.exp_pos _).le))
    _ = (2 : ℝ) ^ n * M := by rw [integral_const_mul, integral_halfGaussian n hdim]; ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem density_weighted_eq (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    GaussianCorrelationConsequences.density lam F x =
      (‖toEuclidean (F x)‖ * Real.exp (-Real.pi * ‖x‖ ^ 2 / 2)) ^ 2 *
        Real.exp (-Real.pi * (lam - 1) * ‖x‖ ^ 2) := by
  rw [GaussianCorrelationConsequences.density_eq,
    ProjectiveProjector.normSq_eq_euclidean_norm_sq]
  change Real.exp (-Real.pi * lam * ‖x‖ ^ 2) * ‖toEuclidean (F x)‖ ^ 2 = _
  rw [mul_pow, ← Real.exp_nat_mul]
  calc
    _ = ‖toEuclidean (F x)‖ ^ 2 * Real.exp (-Real.pi * lam * ‖x‖ ^ 2) := mul_comm _ _
    _ = ‖toEuclidean (F x)‖ ^ 2 *
        (Real.exp (2 * (-Real.pi * ‖x‖ ^ 2 / 2)) *
          Real.exp (-Real.pi * (lam - 1) * ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = _ := (mul_assoc _ _ _).symm

/-- A pointwise bound on the actual trace density, independent of target dimension. -/
theorem density_lift_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    (lam : ℝ) (x : V) :
    GaussianCorrelationConsequences.density lam (lift cs T G) x ≤
      ((2 : ℝ) ^ n * M) ^ 2 * Real.exp (-Real.pi * (lam - 1) * ‖x‖ ^ 2) := by
  rw [density_weighted_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (weighted_norm_lift_le cs n hdim hG hM0 hM x) 2

private theorem integrable_scaledGaussian {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : V => Real.exp (-Real.pi * s * ‖x‖ ^ 2)) := by
  simpa only [zero_mul, add_zero, neg_mul] using
    GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := V)
      (a := Real.pi * s) (mul_pos Real.pi_pos hs) 0

private theorem integral_scaledGaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {s : ℝ} (hs : 0 < s) :
    (∫ x : V, Real.exp (-Real.pi * s * ‖x‖ ^ 2)) = (s ^ n)⁻¹ := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V)
    (b := Real.pi * s) (mul_pos Real.pi_pos hs)
  have he : (Module.finrank ℝ V / 2 : ℝ) = (n : ℝ) := by rw [hdim]; push_cast; ring
  have hb : Real.pi / (Real.pi * s) = s⁻¹ := by field_simp
  simpa only [neg_mul, he, hb, Real.rpow_natCast, inv_pow] using h

/-- The Gaussian window makes the trace density integrable. -/
theorem integrable_density_lift (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    {lam : ℝ} (hlam : 1 < lam) :
    Integrable (GaussianCorrelationConsequences.density lam (lift cs T G)) := by
  apply ((integrable_scaledGaussian (V := V) (sub_pos.mpr hlam)).const_mul
    (((2 : ℝ) ^ n * M) ^ 2)).mono'
    (GaussianCorrelationConsequences.continuous_density lam (continuous_lift cs hG)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (GaussianCorrelationConsequences.density_nonneg _ _ _)]
  exact density_lift_le cs n hdim hG hM0 hM lam x

/-- An exact upper bound for the total trace density of the actual lift. -/
theorem integral_density_lift_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    {lam : ℝ} (hlam : 1 < lam) :
    (∫ x, GaussianCorrelationConsequences.density lam (lift cs T G) x) ≤
      ((2 : ℝ) ^ n * M) ^ 2 * ((lam - 1) ^ n)⁻¹ := by
  calc
    _ ≤ ∫ x : V, ((2 : ℝ) ^ n * M) ^ 2 *
        Real.exp (-Real.pi * (lam - 1) * ‖x‖ ^ 2) := by
      exact integral_mono (integrable_density_lift cs n hdim hG hM0 hM hlam)
        ((integrable_scaledGaussian (V := V) (sub_pos.mpr hlam)).const_mul _)
        (density_lift_le cs n hdim hG hM0 hM lam)
    _ = _ := by rw [integral_const_mul, integral_scaledGaussian n hdim (sub_pos.mpr hlam)]

/-- The trace mass is at most `8^n M^2 Vwindow` for the manuscript's Gaussian window. -/
theorem window_density_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M S : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    (hS : 0 < S) :
    (∫ x, GaussianCorrelationConsequences.density (1 + (S ^ 2)⁻¹) (lift cs T G) x) ≤
      (8 : ℝ) ^ n * M ^ 2 * (S ^ 2 / 2) ^ n := by
  have hpos : 0 < (S ^ 2)⁻¹ := inv_pos.mpr (pow_pos hS 2)
  have h := integral_density_lift_le cs n hdim hG hM0 hM
    (lam := 1 + (S ^ 2)⁻¹) (by linarith)
  have he : 1 + (S ^ 2)⁻¹ - 1 = (S ^ 2)⁻¹ := by ring
  rw [he, inv_pow, inv_inv] at h
  convert h using 1
  have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 3 n]
  rw [h8, div_pow]
  field_simp
  ring

/-- An explicit replacement for the contextual `O(Vwindow²)` in Lemma 20.9. -/
theorem window_squared_mass_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M S : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    (hS : 1 ≤ S) :
    (1 + (S ^ 2)⁻¹) ^ n *
      (∫ x, GaussianCorrelationConsequences.density (1 + (S ^ 2)⁻¹) (lift cs T G) x) ^ 2 ≤
        (128 : ℝ) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hSq : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
  have hInv : (S ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos hS0 2)).2 hSq
  have hLam : 0 ≤ 1 + (S ^ 2)⁻¹ := by positivity
  have hLamLe : 1 + (S ^ 2)⁻¹ ≤ (2 : ℝ) := by linarith
  have hb0 : 0 ≤ ∫ x, GaussianCorrelationConsequences.density
      (1 + (S ^ 2)⁻¹) (lift cs T G) x :=
    integral_nonneg (GaussianCorrelationConsequences.density_nonneg _ _)
  have hb := window_density_integral_le cs n hdim hG hM0 hM hS0
  calc
    _ ≤ (2 : ℝ) ^ n * ((8 : ℝ) ^ n * M ^ 2 * (S ^ 2 / 2) ^ n) ^ 2 := by
      exact mul_le_mul (pow_le_pow_left₀ hLam hLamLe n)
        (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      have h128 : (128 : ℝ) ^ n = (2 : ℝ) ^ n * ((8 : ℝ) ^ n) ^ 2 := by
        rw [show (128 : ℝ) = 2 * 8 ^ 2 by norm_num, mul_pow, ← pow_mul,
          Nat.mul_comm 2 n, pow_mul]
      rw [h128]
      ring

end
end SedenionicHopf.BargmannLift
