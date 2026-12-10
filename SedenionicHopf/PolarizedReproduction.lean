import SedenionicHopf.PolarizedCell
import SedenionicHopf.GaussianFourierTest

/-!
# Gaussian reproduction for entire sections

Circular averaging on the complex line through each integration point
leaves the Gaussian weight unchanged. Fubini and the Cauchy formula
therefore give reproduction at zero. Translation and a holomorphic
exponential give it at any center.
-/

namespace SedenionicHopf.PolarizedReproduction

open MeasureTheory Set Metric Complex EuclideanWirtinger PolarizedMultiplier
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n q : ℕ}

private theorem mean_circle {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    (∫ t : ℝ in Ioc 0 (2 * π), g (circleMap 0 1 t)) = (2 * π : ℂ) * g 0 := by
  have h := hg.differentiableOn.circleIntegral_sub_inv_smul
    (mem_ball_self (x := (0 : ℂ)) zero_lt_one)
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm I, ← (h.trans (smul_eq_mul _ _))]
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have hn : circleMap 0 1 t ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_circleMap_zero])
  simp only [deriv_circleMap, smul_eq_mul, sub_zero]
  field_simp
  ring

private def rotation (n : ℕ) (t : ℝ) : Source n ≃ₗᵢ[ℝ] Source n where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ (Source n) (circleMap 0 1 t)
    (norm_ne_zero_iff.mp (by simp [norm_circleMap_zero]))).restrictScalars ℝ
  norm_map' x := by
    change ‖circleMap 0 1 t • x‖ = ‖x‖
    simp [norm_smul, norm_circleMap_zero]

/-- The angular average of the entire factor may be taken inside an
absolutely convergent weighted integral in any complex dimension. -/
theorem mean_radial {f : Source n → ℂ} (hf : Differentiable ℂ f) (a : ℝ)
    (hi : Integrable (fun x => f x * (Real.exp (-a * ‖x‖ ^ 2) : ℂ))) :
    (∫ x, f x * (Real.exp (-a * ‖x‖ ^ 2) : ℂ)) =
      f 0 * (∫ x : Source n, (Real.exp (-a * ‖x‖ ^ 2) : ℂ)) := by
  let g (x : Source n) := f x * (Real.exp (-a * ‖x‖ ^ 2) : ℂ)
  let H (t : ℝ) (x : Source n) := g (rotation n t x)
  have hrot (t : ℝ) : (∫ x, H t x) = ∫ x, g x :=
    (rotation n t).measurePreserving.integral_comp
      (rotation n t).toHomeomorph.measurableEmbedding g
  have hn (t : ℝ) : (∫ x, ‖H t x‖) = ∫ x, ‖g x‖ :=
    (rotation n t).measurePreserving.integral_comp
      (rotation n t).toHomeomorph.measurableEmbedding (fun x => ‖g x‖)
  have hc : Continuous (Function.uncurry H) := by
    change Continuous (fun p : ℝ × Source n => g (circleMap 0 1 p.1 • p.2))
    have hg : Continuous g := hf.continuous.mul (by fun_prop)
    exact hg.comp ((continuous_circleMap 0 1).comp continuous_fst |>.smul continuous_snd)
  have hh : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc 0 (2 * π))).prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t =>
        ((rotation n t).measurePreserving.integrable_comp hi.aestronglyMeasurable).mpr hi
    · simp only [Function.uncurry_apply_pair, hn]
      exact integrable_const _
  have hmean (x : Source n) : (∫ t : ℝ in Ioc 0 (2 * π), H t x) =
      (2 * π : ℂ) * f 0 * (Real.exp (-a * ‖x‖ ^ 2) : ℂ) := by
    have hd : Differentiable ℂ (fun z : ℂ => f (z • x)) :=
      hf.comp (differentiable_id.smul_const x)
    have he (t : ℝ) : H t x = f (circleMap 0 1 t • x) * (Real.exp (-a * ‖x‖ ^ 2) : ℂ) := by
      unfold H g
      rw [(rotation n t).norm_map]
      rfl
    simp_rw [he, integral_mul_const, mean_circle hd, zero_smul]
  have hs := integral_integral_swap (f := H) hh
  simp_rw [hrot, hmean, integral_const_mul] at hs
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity),
    real_smul, ofReal_mul, ofReal_ofNat, mul_assoc (2 * (π : ℂ)) (f 0)] at hs
  exact mul_left_cancel₀ (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
    : (2 * π : ℂ) ≠ 0) hs

private theorem gaussian_mass (n : ℕ) (hq : 0 < q) :
    (∫ x : Source n, (Real.exp (-(π * q) * ‖x‖ ^ 2) : ℂ)) = ((q : ℂ) ^ n)⁻¹ := by
  have hdim : Module.finrank ℝ (Source n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [integral_complex_ofReal, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), hdim]
  push_cast
  rw [show 2 * (n : ℝ) / 2 = n by ring, Real.rpow_natCast,
    show π / (π * (q : ℝ)) = (q : ℝ)⁻¹ by field_simp]
  push_cast
  ring

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {b : Basis ι ℝ (Source n)} {B : ι → ι → ℤ} {f : Source n → ℂ}

/-- Automorphy and continuity give a uniform bound for the weighted norm. -/
theorem weighted_bound (hc : Continuous f)
    (hf : ∀ r z, f (z + point b r) = multiplier q b B r z * f z) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ^ 2 * Real.exp (-π * q * ‖z‖ ^ 2) ≤ C := by
  let g (z : Source n) := ‖f z‖ ^ 2 * Real.exp (-π * q * ‖z‖ ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨K, hK, h⟩ := PolarizedCell.compact_representatives b
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨y, hy, r, rfl⟩ := h z
  exact (density_periodic q b B f hf r y).le.trans ((le_abs_self (g y)).trans (hC y hy))

/-- The integrand for the Gaussian reproduction formula. -/
def integrand (q : ℕ) (f : Source n → ℂ) (z x : Source n) : ℂ :=
  (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪x, z⟫_ℂ) * f x *
    (Real.exp (-π * (q : ℝ) * ‖x‖^2) : ℂ)

private def translate (q : ℕ) (f : Source n → ℂ) (z u : Source n) : ℂ :=
  (q : ℂ)^n * Complex.exp (-(π * (q : ℂ)) * ⟪z, u⟫_ℂ) * f (z + u)

private theorem integrand_translate (q : ℕ) (f : Source n → ℂ) (z u : Source n) :
    integrand q f z (z + u) = translate q f z u * (Real.exp (-(π*q) * ‖u‖^2) : ℂ) := by
  have he (x : Source n) : (‖x‖ : ℂ)^2 = ⟪x, x⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  simp only [integrand, translate, ofReal_exp, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_natCast, he, inner_add_left, inner_add_right]
  rw [mul_right_comm _ (f _), mul_right_comm _ (f _),
    mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
    mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  ring_nf

private theorem translate_norm (q : ℕ) (f : Source n → ℂ) (z u : Source n) :
    ‖translate q f z u * (Real.exp (-(π*q) * ‖u‖^2) : ℂ)‖ ^ 2 =
      (q : ℝ)^(2*n) * Real.exp (π * q * ‖z‖^2) *
      (‖f (z+u)‖^2 * Real.exp (-π*q*‖z+u‖^2)) *
      Real.exp (-(π*q) * ‖u‖^2) := by
  simp only [translate, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, natCast_re, natCast_im,
    zero_mul, mul_zero, add_zero, sub_zero, neg_zero, norm_add_sq (𝕜 := ℂ)]
  simp only [← Real.exp_nat_mul]
  push_cast
  rw [show (q : ℝ)^(2*n) = ((q : ℝ)^n)^2 by rw [mul_comm 2 n, pow_mul]]
  have he (a b c d e : ℝ) (hh : a + b = c + d + e) (x y : ℝ) :
      x * Real.exp a * y * Real.exp b =
        x * Real.exp c * (y * Real.exp d) * Real.exp e := by
    have heq := congrArg Real.exp hh
    simp only [Real.exp_add] at heq
    linear_combination x * y * heq
  apply he
  rw [show RCLike.re ⟪z, u⟫_ℂ = (⟪z, u⟫_ℂ).re by rfl]
  ring

theorem integrable_integrand (hq : 0 < q) (hc : Continuous f)
    (hf : ∀ r z, f (z + point b r) = multiplier q b B r z * f z) (z : Source n) :
    Integrable (integrand q f z) := by
  obtain ⟨C, hC⟩ := weighted_bound hc hf
  let A := (q : ℝ)^(2*n) * Real.exp (π * q * ‖z‖^2)
  have h : Continuous (integrand q f z) := by unfold integrand; fun_prop
  rw [← (measurePreserving_add_left volume z).integrable_comp h.aestronglyMeasurable]
  apply ((GaussianFourierTest.integrable_real_gaussian
    (V := Source n) (show 0 < π * q / 2 by positivity)).const_mul (√(A * C))).mono'
    (h.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  filter_upwards with u
  rw [Function.comp_apply, integrand_translate]
  apply le_of_sq_le_sq _ (by positivity)
  rw [translate_norm, mul_pow (√(A * C)), ← Real.exp_nat_mul]
  have he : (2 : ℕ) * (-(π * (q : ℝ) / 2) * ‖u‖ ^ 2) = -(π * q) * ‖u‖ ^ 2 := by
    push_cast; ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [Real.sq_sqrt (mul_nonneg hA hC0)]
  exact mul_le_mul_of_nonneg_left (hC (z+u)) hA

/-- Gaussian reproduction on the full space, including absolute convergence. -/
theorem reproduce (hq : 0 < q) (hd : Differentiable ℂ f)
    (hf : ∀ r z, f (z + point b r) = multiplier q b B r z * f z) (z : Source n) :
    (∫ x, integrand q f z x) = f z := by
  have ht : Differentiable ℂ (translate q f z) := by
    have hl : Differentiable ℂ (fun u => ⟪z, u⟫_ℂ) := (innerSL ℂ z).differentiable
    unfold translate
    fun_prop
  have hi := integrable_integrand hq hd.continuous hf z
  have hi' := ((measurePreserving_add_left volume z).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  simp only [Function.comp_def, integrand_translate] at hi'
  rw [← integral_add_left_eq_self (integrand q f z) z]
  simp_rw [integrand_translate]
  rw [mean_radial ht _ hi', gaussian_mass n hq]
  simp only [translate, inner_zero_right, mul_zero, Complex.exp_zero, mul_one, add_zero]
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero n (by exact_mod_cast hq.ne')), one_mul]

end
end SedenionicHopf.PolarizedReproduction
