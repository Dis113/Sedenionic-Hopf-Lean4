import SedenionicHopf.FourierPositive
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gaussian Fourier calculations for the elementary test

All transforms in this file are Mathlib Fourier integrals, with frequency in
cycles per unit length. The Gaussian identities use the standard Euclidean
Lebesgue measure.
-/

namespace SedenionicHopf.GaussianFourierTest

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Complex-parameter Gaussian; for real positive `b` it is real and positive. -/
noncomputable def gaussian (b : ℂ) (x : V) : ℂ := Complex.exp (-b * (‖x‖ : ℂ) ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gaussian_real (b : ℝ) (x : V) :
    gaussian (b : ℂ) x = (Real.exp (-b * ‖x‖ ^ 2) : ℂ) := by
  simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_gaussian (b : ℂ) (x : V) :
    ‖gaussian b x‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
  rw [gaussian, Complex.norm_exp, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_gaussian (b : ℂ) : Continuous (gaussian b : V → ℂ) := by
  unfold gaussian
  fun_prop

theorem integrable_gaussian {b : ℂ} (hb : 0 < b.re) : Integrable (gaussian b : V → ℂ) := by
  simpa only [gaussian, zero_mul, add_zero] using
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hb 0 (0 : V))

theorem integrable_real_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => Real.exp (-b * ‖x‖ ^ 2)) := by
  simpa only [norm_gaussian, Complex.ofReal_re] using
    (integrable_gaussian (V := V) (b := (b : ℂ)) hb).norm

/-- The literal Fourier integral of the Gaussian in real dimension `2*n`. -/
theorem fourier_gaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {b : ℂ} (hb : 0 < b.re) (ξ : V) :
    𝓕 (gaussian b : V → ℂ) ξ =
      (Real.pi / b) ^ n * Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) := by
  have h := fourierIntegral_gaussian_innerProductSpace (V := V) hb ξ
  have he : (Module.finrank ℝ V / 2 : ℂ) = (n : ℂ) := by
    rw [hdim]
    push_cast
    ring
  simpa only [gaussian, he, Complex.cpow_natCast] using h

private theorem sq_gaussian_bound {b : ℝ} (hb : 0 < b) (t : ℝ) :
    t * Real.exp (-b * t) ≤ (2 / b) * Real.exp (-(b / 2) * t) := by
  let u := (b / 2) * t
  have hu : u * Real.exp (-u) ≤ 1 := by
    calc
      u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := by
        gcongr
        linarith [Real.add_one_le_exp u]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he : Real.exp (-b * t) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [u]
    ring
  rw [he]
  calc
    t * (Real.exp (-u) * Real.exp (-u)) =
        (2 / b) * (u * Real.exp (-u)) * Real.exp (-u) := by
          dsimp only [u]
          field_simp
          ring
    _ ≤ (2 / b) * 1 * Real.exp (-u) := by gcongr
    _ = (2 / b) * Real.exp (-(b / 2) * t) := by simp [u]

theorem integrable_sq_real_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) := by
  apply ((integrable_real_gaussian (V := V) (half_pos hb)).const_mul (2 / b)).mono'
    (by exact (show Continuous (fun x : V => ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2))
      from by fun_prop).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact sq_gaussian_bound hb (‖x‖ ^ 2)

theorem integrable_sq_gaussian {b : ℂ} (hb : 0 < b.re) :
    Integrable (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) := by
  apply (integrable_sq_real_gaussian (V := V) hb).mono' (by
    exact (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
      (continuous_gaussian b).aestronglyMeasurable)
  filter_upwards with x
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gaussian,
    abs_of_nonneg (sq_nonneg (‖x‖))]
  rfl

/-- Differentiation in the Gaussian parameter yields the actual weighted Fourier integral. -/
theorem hasDerivAt_fourier_gaussian {b : ℂ} (hb : 0 < b.re) (ξ : V) :
    HasDerivAt (fun z : ℂ => 𝓕 (gaussian z : V → ℂ) ξ)
      (-𝓕 (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) ξ) b := by
  let F (z : ℂ) (x : V) := conj (FourierPositive.phase x ξ) * gaussian z x
  let F' (z : ℂ) (x : V) :=
    conj (FourierPositive.phase x ξ) * (-(‖x‖ : ℂ) ^ 2 * gaussian z x)
  have hp : Continuous (fun x : V => FourierPositive.phase x ξ) := by
    unfold FourierPositive.phase
    exact continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hphase : Continuous (fun x : V => conj (FourierPositive.phase x ξ)) :=
    continuous_star.comp hp
  have hFc (z : ℂ) : Continuous (F z) := hphase.mul (continuous_gaussian z)
  have hF'c (z : ℂ) : Continuous (F' z) := hphase.mul
    (((Complex.continuous_ofReal.comp continuous_norm).pow 2).neg.mul (continuous_gaussian z))
  have hFnorm (z : ℂ) (x : V) : ‖F z x‖ = ‖gaussian z x‖ := by
    simp only [F, norm_mul, RCLike.norm_conj, FourierPositive.norm_phase, one_mul]
  have hF'norm (z : ℂ) (x : V) :
      ‖F' z x‖ = ‖x‖ ^ 2 * Real.exp (-z.re * ‖x‖ ^ 2) := by
    simp only [F', norm_mul, RCLike.norm_conj, FourierPositive.norm_phase,
      one_mul, norm_neg, norm_pow, Complex.norm_real, norm_norm, norm_gaussian]
  have hFint : Integrable (F b) :=
    (integrable_gaussian hb).norm.mono' (hFc b).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (hFnorm b x).le))
  have hnear {z : ℂ} (hz : z ∈ Metric.ball b (b.re / 2)) : b.re / 2 ≤ z.re := by
    have hn : ‖z - b‖ < b.re / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hr : |z.re - b.re| < b.re / 2 :=
      (show |z.re - b.re| ≤ ‖z - b‖ from Complex.abs_re_le_norm (z - b)).trans_lt hn
    linarith [(abs_lt.mp hr).1]
  have hd (z : ℂ) (x : V) : HasDerivAt (fun z => F z x) (F' z x) z := by
    convert (((hasDerivAt_id z).neg.mul_const ((‖x‖ : ℂ) ^ 2)).cexp.const_mul
      (conj (FourierPositive.phase x ξ))) using 1
    dsimp only [F, F', gaussian, id_eq]
    ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun x : V =>
      ‖x‖ ^ 2 * Real.exp (-(b.re / 2) * ‖x‖ ^ 2)) (half_pos hb)
    (Filter.Eventually.of_forall (fun z => (hFc z).aestronglyMeasurable))
    hFint (hF'c b).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x z hz => by
      rw [hF'norm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hnear hz)) (sq_nonneg _))) (sq_nonneg _)))
    (integrable_sq_real_gaussian (half_pos hb))
    (Filter.Eventually.of_forall (fun x z _ => hd z x))
  convert hderiv using 1
  · funext z
    rw [← FourierPositive.transform_volume, FourierPositive.transform_eq]
  · rw [← FourierPositive.transform_volume, FourierPositive.transform_eq, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F']
    rw [Complex.ofReal_pow]
    ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hasDerivAt_spectrum (n : ℕ) {b : ℂ} (hb : b ≠ 0) (ξ : V) :
    HasDerivAt (fun z : ℂ => (Real.pi / z) ^ n *
      Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / z))
      ((Real.pi / b) ^ n * Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) *
        (-(n : ℂ) / b + Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b ^ 2)) b := by
  have hp := ((hasDerivAt_const b (Real.pi : ℂ)).div (hasDerivAt_id b) hb).pow n
  have he := ((hasDerivAt_const b (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2)).div
    (hasDerivAt_id b) hb).cexp
  simp only [id_eq] at hp he
  apply (hp.mul he).congr_deriv
  cases n with
  | zero =>
      simp only [Nat.cast_zero, pow_zero, zero_mul, zero_div, neg_zero, zero_add, one_mul]
      ring
  | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hb]
      ring

/-- The Fourier integral of the squared-norm-weighted Gaussian. -/
theorem fourier_sq_gaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {b : ℂ} (hb : 0 < b.re) (ξ : V) :
    𝓕 (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) ξ =
      (Real.pi / b) ^ n * Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) *
        ((n : ℂ) / b - Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b ^ 2) := by
  have hbne : b ≠ 0 := by intro h; simp [h] at hb
  have hpos : ∀ᶠ z : ℂ in 𝓝 b, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb
  have heq : (fun z : ℂ => 𝓕 (gaussian z : V → ℂ) ξ) =ᶠ[𝓝 b]
      (fun z : ℂ => (Real.pi / z) ^ n *
        Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / z)) := by
    filter_upwards [hpos] with z hz
    exact fourier_gaussian n hdim hz ξ
  have hd := (hasDerivAt_fourier_gaussian hb ξ).unique
    ((hasDerivAt_spectrum n hbne ξ).congr_of_eventuallyEq heq)
  calc
    _ = -(-𝓕 (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) ξ) := by ring
    _ = -((Real.pi / b) ^ n * Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) *
        (-(n : ℂ) / b + Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b ^ 2)) := by rw [hd]
    _ = _ := by ring

/-- The elementary degree-two Gaussian test, with a complex parameter. -/
noncomputable def polynomialGaussian (b : ℂ) (x : V) : ℂ :=
  (1 - (‖x‖ : ℂ) ^ 2) * gaussian b x

theorem integrable_polynomialGaussian {b : ℂ} (hb : 0 < b.re) :
    Integrable (polynomialGaussian b : V → ℂ) := by
  convert (integrable_gaussian (V := V) hb).sub (integrable_sq_gaussian (V := V) hb) using 1
  funext x
  simp only [Pi.sub_apply, polynomialGaussian, Complex.ofReal_pow]
  ring

/-- The actual Fourier formula for the elementary polynomial Gaussian. -/
theorem fourier_polynomialGaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {b : ℂ} (hb : 0 < b.re) (ξ : V) :
    𝓕 (polynomialGaussian b : V → ℂ) ξ =
      (Real.pi / b) ^ n * Complex.exp (-Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) *
        (1 - (n : ℂ) / b + Real.pi ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b ^ 2) := by
  have hsplit : (polynomialGaussian b : V → ℂ) =
      (fun x => gaussian b x - ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) := by
    funext x
    simp only [polynomialGaussian, Complex.ofReal_pow]
    ring
  rw [hsplit, Real.fourierIntegral_eq]
  simp_rw [smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 (integrable_gaussian hb))
    ((Real.fourierIntegral_convergent_iff ξ).2 (integrable_sq_gaussian hb))]
  change 𝓕 (gaussian b : V → ℂ) ξ -
    𝓕 (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ) * gaussian b x) ξ = _
  rw [fourier_gaussian n hdim hb, fourier_sq_gaussian n hdim hb]
  ring

/-- The real test `a(x) = (1-‖x‖²) exp(-π s ‖x‖²)` from the manuscript. -/
noncomputable def elementaryTest (s : ℝ) (x : V) : ℝ :=
  (1 - ‖x‖ ^ 2) * Real.exp (-(Real.pi * s) * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementaryTest_complex (s : ℝ) (x : V) :
    (elementaryTest s x : ℂ) = polynomialGaussian ((Real.pi * s : ℝ) : ℂ) x := by
  rw [polynomialGaussian, gaussian_real]
  simp only [elementaryTest, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementaryTest_origin (s : ℝ) : elementaryTest (V := V) s 0 = 1 := by
  simp [elementaryTest]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementaryTest_nonpos (s : ℝ) {x : V} (hx : 1 ≤ ‖x‖) :
    elementaryTest s x ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
  nlinarith [norm_nonneg x]

theorem elementaryTest_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : V => (elementaryTest s x : ℂ)) := by
  simpa only [elementaryTest_complex] using
    (integrable_polynomialGaussian (V := V)
      (b := ((Real.pi * s : ℝ) : ℂ)) (mul_pos Real.pi_pos hs))

/-- Normalized, literal Fourier formula, including the polynomial factor. -/
theorem fourier_elementaryTest (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {s : ℝ} (hs : 0 < s) (ξ : V) :
    𝓕 (fun x : V => (elementaryTest s x : ℂ)) ξ =
      (((s ^ n)⁻¹ * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / s) *
        (1 - (n : ℝ) / (Real.pi * s) + ‖ξ‖ ^ 2 / s ^ 2) : ℝ) : ℂ) := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < (((Real.pi * s : ℝ) : ℂ)).re := mul_pos Real.pi_pos hs
  have hf : (fun x : V => (elementaryTest s x : ℂ)) =
      polynomialGaussian ((Real.pi * s : ℝ) : ℂ) := funext (elementaryTest_complex s)
  rw [hf, fourier_polynomialGaussian n hdim hb]
  push_cast
  have hr : (Real.pi : ℂ) / (Real.pi * s) = (s : ℂ)⁻¹ := by field_simp [hpiC, hsC]
  have he : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi * s) =
      -Real.pi * (‖ξ‖ : ℂ) ^ 2 / s := by field_simp [hpiC, hsC]; ring
  have hw : (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (Real.pi * s) ^ 2 =
      (‖ξ‖ : ℂ) ^ 2 / s ^ 2 := by field_simp [hpiC, hsC]; ring
  rw [hr, he, hw, inv_pow]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementaryTest_radial (s : ℝ) {x y : V} (h : ‖x‖ = ‖y‖) :
    elementaryTest s x = elementaryTest s y := by simp only [elementaryTest, h]

/-- The value of the Gaussian scale used in the elementary bound. -/
noncomputable def scale (n : ℕ) : ℝ := ((n : ℝ) + 1) / Real.pi

theorem scale_pos (n : ℕ) : 0 < scale n := div_pos (by positivity) Real.pi_pos

theorem pi_mul_scale (n : ℕ) : Real.pi * scale n = (n : ℝ) + 1 := by
  unfold scale
  field_simp

theorem fourier_elementaryTest_real (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {s : ℝ} (hs : 0 < s) (ξ : V) :
    (𝓕 (fun x : V => (elementaryTest s x : ℂ)) ξ).im = 0 := by
  rw [fourier_elementaryTest n hdim hs]
  rfl

/-- Strict Fourier positivity at the selected scale, for every frequency. -/
theorem fourier_elementaryTest_pos (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    (ξ : V) :
    0 < (𝓕 (fun x : V => (elementaryTest (scale n) x : ℂ)) ξ).re := by
  rw [fourier_elementaryTest n hdim (scale_pos n)]
  simp only [Complex.ofReal_re, pi_mul_scale]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hn).2 (by linarith)
  have hc : 0 < 1 - (n : ℝ) / ((n : ℝ) + 1) + ‖ξ‖ ^ 2 / scale n ^ 2 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hfrac) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_pos (mul_pos (inv_pos.mpr (pow_pos (scale_pos n) n)) (Real.exp_pos _)) hc

theorem fourier_elementaryTest_origin (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n) :
    𝓕 (fun x : V => (elementaryTest (scale n) x : ℂ)) 0 =
      (((scale n ^ n)⁻¹ / ((n : ℝ) + 1) : ℝ) : ℂ) := by
  rw [fourier_elementaryTest n hdim (scale_pos n)]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, Real.exp_zero, mul_one, add_zero, pi_mul_scale]
  have hc : (1 : ℝ) - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
    field_simp
  rw [hc, div_eq_mul_inv]
  simp [div_eq_mul_inv]

theorem elementary_origin_ratio (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n) :
    elementaryTest (V := V) (scale n) 0 /
        (𝓕 (fun x : V => (elementaryTest (scale n) x : ℂ)) 0).re =
      ((n : ℝ) + 1) * scale n ^ n := by
  rw [elementaryTest_origin, fourier_elementaryTest_origin n hdim]
  simp only [Complex.ofReal_re]
  field_simp
  ring

/-- The exponent obtained from the actual origin ratio of the elementary Fourier test. -/
theorem elementary_exponent (n : ℕ) (hn : 0 < n)
    (hdim : Module.finrank ℝ V = 2 * n) :
    (Real.pi / 2) *
      (elementaryTest (V := V) (scale n) 0 /
        (𝓕 (fun x : V => (elementaryTest (scale n) x : ℂ)) 0).re) ^ (1 / (n : ℝ)) =
      ((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (scale n ^ n) ^ (1 / (n : ℝ)) = scale n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (scale_pos n).le]
    simp [hnR]
  rw [elementary_origin_ratio n hdim,
    Real.mul_rpow (by positivity) (pow_nonneg (scale_pos n).le n), hpow,
    Real.rpow_add (by positivity)]
  simp only [Real.rpow_one, scale]
  field_simp
  ring

/-- In complex dimension one the elementary test has exponent `B = 2`. -/
theorem elementary_exponent_one (hdim : Module.finrank ℝ V = 2) :
    (Real.pi / 2) *
      (elementaryTest (V := V) (scale 1) 0 /
        (𝓕 (fun x : V => (elementaryTest (scale 1) x : ℂ)) 0).re) = 2 := by
  have h := elementary_exponent (V := V) 1 (by decide) (by simpa using hdim)
  norm_num at h
  exact h

/-- The numerical value of `2B` in complex dimension five. This is a
Fourier-test calculation and does not assert a compact-source transfer theorem. -/
theorem twice_elementary_exponent_five (hdim : Module.finrank ℝ V = 10) :
    Real.pi *
      (elementaryTest (V := V) (scale 5) 0 /
        (𝓕 (fun x : V => (elementaryTest (scale 5) x : ℂ)) 0).re) ^ (1 / 5 : ℝ) =
      (6 : ℝ) ^ (6 / 5 : ℝ) := by
  have h := elementary_exponent (V := V) 5 (by decide) (by simpa using hdim)
  norm_num at h
  calc
    _ = 2 * ((Real.pi / 2) *
      (elementaryTest (V := V) (scale 5) 0 /
        (𝓕 (fun x : V => (elementaryTest (scale 5) x : ℂ)) 0).re) ^ (1 / 5 : ℝ)) := by ring
    _ = 2 * ((6 : ℝ) ^ (6 / 5 : ℝ) / 2) := congrArg (fun x : ℝ => 2 * x) h
    _ = _ := by ring

end SedenionicHopf.GaussianFourierTest
