import SedenionicHopf.GaussianSchwartz
import SedenionicHopf.GaussianFourierTest

/-!
# A concrete Schwartz certificate for the elementary Fourier bound

The witness below is the actual function
`(1-‖x‖²) exp(-(n+1)‖x‖²)` on a real inner product space of dimension `2*n`.
Its Schwartz regularity, literal Fourier transform, sign conditions and
origin ratio are proved in the imported modules. This file assembles those
results and computes the manuscript's exponent `B` for this witness.

The constants are Fourier-test constants. No compact-source transfer or
holomorphic metric-to-overlap implication is asserted here.
-/

namespace SedenionicHopf.GaussianFourierCertificate

open scoped FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The elementary Fourier test, now as an actual Schwartz function. -/
noncomputable def elementary (n : ℕ) : SchwartzMap V ℂ :=
  GaussianSchwartz.polynomialGaussianSchwartz ((n : ℝ) + 1) (by positivity)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem elementary_apply (n : ℕ) (x : V) :
    elementary n x =
      (GaussianFourierTest.elementaryTest (GaussianFourierTest.scale n) x : ℂ) := by
  simp only [elementary, GaussianSchwartz.polynomialGaussianSchwartz_apply,
    GaussianFourierTest.elementaryTest_complex, GaussianFourierTest.polynomialGaussian,
    GaussianFourierTest.gaussian, GaussianFourierTest.pi_mul_scale]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementary_coe (n : ℕ) : (elementary (V := V) n : V → ℂ) =
    fun x => (GaussianFourierTest.elementaryTest (GaussianFourierTest.scale n) x : ℂ) :=
  funext (elementary_apply n)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementary_real (n : ℕ) (x : V) : (elementary n x).im = 0 := by
  rw [elementary_apply]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementary_radial (n : ℕ) {x y : V} (h : ‖x‖ = ‖y‖) :
    elementary n x = elementary n y := by
  rw [elementary_apply, elementary_apply, GaussianFourierTest.elementaryTest_radial _ h]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementary_even (n : ℕ) (x : V) : elementary n (-x) = elementary n x :=
  elementary_radial n (norm_neg x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem elementary_nonpos_outside (n : ℕ) {x : V} (hx : 1 ≤ ‖x‖) :
    (elementary n x).re ≤ 0 := by
  simpa only [elementary_apply, Complex.ofReal_re] using
    GaussianFourierTest.elementaryTest_nonpos (GaussianFourierTest.scale n) hx

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem elementary_origin (n : ℕ) : elementary (V := V) n 0 = 1 := by
  simp only [elementary_apply, GaussianFourierTest.elementaryTest_origin, Complex.ofReal_one]

theorem elementary_hasNonnegativeFourier (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) :
    FourierPositive.HasNonnegativeFourier (elementary (V := V) n) := by
  intro ξ
  rw [elementary_coe]
  exact ⟨GaussianFourierTest.fourier_elementaryTest_real n hdim
      (GaussianFourierTest.scale_pos n) ξ,
    (GaussianFourierTest.fourier_elementaryTest_pos n hdim ξ).le⟩

theorem elementary_fourier_origin (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n) :
    𝓕 (elementary (V := V) n) 0 =
      (((GaussianFourierTest.scale n ^ n)⁻¹ / ((n : ℝ) + 1) : ℝ) : ℂ) := by
  rw [elementary_coe]
  exact GaussianFourierTest.fourier_elementaryTest_origin n hdim

theorem elementary_fourier_origin_pos (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) :
    0 < (𝓕 (elementary (V := V) n) 0).re := by
  rw [elementary_coe]
  exact GaussianFourierTest.fourier_elementaryTest_pos n hdim 0

/-- Exact `B(a)` computed from the actual Fourier value at zero. -/
theorem elementary_exponent (n : ℕ) (hn : 0 < n)
    (hdim : Module.finrank ℝ V = 2 * n) :
    (Real.pi / 2) *
      ((elementary (V := V) n 0).re / (𝓕 (elementary (V := V) n) 0).re) ^
        (1 / (n : ℝ)) = ((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2 := by
  rw [elementary_apply, Complex.ofReal_re, elementary_coe]
  exact GaussianFourierTest.elementary_exponent n hn hdim

theorem elementary_exponent_one (hdim : Module.finrank ℝ V = 2) :
    (Real.pi / 2) *
      ((elementary (V := V) 1 0).re / (𝓕 (elementary (V := V) 1) 0).re) = 2 := by
  rw [elementary_apply, Complex.ofReal_re, elementary_coe]
  exact GaussianFourierTest.elementary_exponent_one hdim

/-- The value `6^(6/5)` is `2B` for this explicit witness in real dimension ten. -/
theorem twice_elementary_exponent_five (hdim : Module.finrank ℝ V = 10) :
    Real.pi *
      ((elementary (V := V) 5 0).re / (𝓕 (elementary (V := V) 5) 0).re) ^ (1 / 5 : ℝ) =
        (6 : ℝ) ^ (6 / 5 : ℝ) := by
  rw [elementary_apply, Complex.ofReal_re, elementary_coe]
  exact GaussianFourierTest.twice_elementary_exponent_five hdim

/-- A fully instantiated elementary certificate, with no assumed Fourier formula. -/
theorem exists_elementary_certificate (n : ℕ) (hn : 0 < n)
    (hdim : Module.finrank ℝ V = 2 * n) :
    ∃ a : SchwartzMap V ℂ,
      (∀ x, (a x).im = 0) ∧
      (∀ x y, ‖x‖ = ‖y‖ → a x = a y) ∧
      FourierPositive.HasNonnegativeFourier a ∧
      a 0 = 1 ∧ 0 < (𝓕 a 0).re ∧
      (∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) ∧
      (Real.pi / 2) * ((a 0).re / (𝓕 a 0).re) ^ (1 / (n : ℝ)) =
        ((n : ℝ) + 1) ^ (1 + 1 / (n : ℝ)) / 2 :=
  ⟨elementary n, elementary_real n, fun _ _ h => elementary_radial n h,
    elementary_hasNonnegativeFourier n hdim, elementary_origin n,
    elementary_fourier_origin_pos n hdim, fun _ h => elementary_nonpos_outside n h,
    elementary_exponent n hn hdim⟩

end SedenionicHopf.GaussianFourierCertificate
