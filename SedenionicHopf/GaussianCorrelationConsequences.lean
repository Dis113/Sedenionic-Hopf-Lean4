import SedenionicHopf.ParsevalL1
import SedenionicHopf.ComplexStructure
import SedenionicHopf.ProjectiveProjector
import SedenionicHopf.GaussianSchwartz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Prod

/-!
# Consequences of the Gaussian correlation transform

The definitions are the actual weighted outer product, its trace, the phased
correlation and the deconvolved Fourier transform in Lemma 20.9. The transform
identity is an intermediate hypothesis here; its Bargmann proof is supplied
by the application module. Parseval and the matrix Cauchy--Schwarz inequality
then supply the second identity and the sharp total integral estimate.
-/

namespace SedenionicHopf.GaussianCorrelationConsequences

open Matrix MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ}

/-- The actual weighted rank-one matrix `exp(-πlam‖x‖²) F(x)F(x)*`. -/
def matrixField (lam : ℝ) (F : V → Fin d → ℂ) (x : V) : Matrix (Fin d) (Fin d) ℂ :=
  Real.exp (-Real.pi * lam * ‖x‖ ^ 2) • ProjectiveProjector.outer (F x)

/-- The real trace of the weighted outer product. -/
def density (lam : ℝ) (F : V → Fin d → ℂ) (x : V) : ℝ :=
  (Matrix.trace (matrixField lam F x)).re

/-- The literal phase-weighted correlation; the final argument is the Fourier variable's source. -/
def correlation (cs : ComplexStructure V) (lam : ℝ) (F : V → Fin d → ℂ)
    (h x : V) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (lam : ℂ) * (⟪x, cs.J h⟫ : ℂ) -
    (Real.pi : ℂ) * (lam : ℂ) * ((‖x‖ : ℂ) ^ 2 + (‖h‖ : ℂ) ^ 2 / 4)) *
    ProjectiveProjector.hermitianProduct
      (F (x - (1 / 2 : ℝ) • h)) (F (x + (1 / 2 : ℝ) • h))

/-- The actual Fourier transform of the trace with the Gaussian factor removed. -/
def deconvolved (lam : ℝ) (F : V → Fin d → ℂ) (ξ : V) : ℂ :=
  (Real.exp (Real.pi * ‖ξ‖ ^ 2 / (2 * lam)) : ℂ) *
    𝓕 (fun x => (density lam F x : ℂ)) ξ

/-- Actual matrix overlap, used in the correlation integral. -/
def traceOverlap (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) : ℝ :=
  (Matrix.trace (matrixField lam F x * matrixField lam F y)).re

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem trace_matrixField (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    Matrix.trace (matrixField lam F x) =
      ((Real.exp (-Real.pi * lam * ‖x‖ ^ 2) * ProjectiveProjector.normSq (F x) : ℝ) : ℂ) := by
  rw [matrixField, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply,
    ProjectiveProjector.outer, Complex.mul_conj, ProjectiveProjector.normSq,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.real_smul]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem density_eq (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    density lam F x = Real.exp (-Real.pi * lam * ‖x‖ ^ 2) * ProjectiveProjector.normSq (F x) := by
  rw [density, trace_matrixField, Complex.ofReal_re]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem density_nonneg (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    0 ≤ density lam F x := by
  rw [density_eq]
  exact mul_nonneg (Real.exp_nonneg _) (ProjectiveProjector.normSq_nonneg _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem traceOverlap_eq (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    traceOverlap lam F x y =
      Real.exp (-Real.pi * lam * ‖x‖ ^ 2) * Real.exp (-Real.pi * lam * ‖y‖ ^ 2) *
        Complex.normSq (ProjectiveProjector.hermitianProduct (F x) (F y)) := by
  rw [traceOverlap, matrixField, matrixField, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, ProjectiveProjector.trace_outer_mul_outer]
  simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re]
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The literal complex trace is real, so taking its real part loses no information. -/
theorem trace_matrixField_mul (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    Matrix.trace (matrixField lam F x * matrixField lam F y) =
      (traceOverlap lam F x y : ℂ) := by
  rw [traceOverlap_eq, matrixField, matrixField, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, ProjectiveProjector.trace_outer_mul_outer]
  simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem traceOverlap_symm (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    traceOverlap lam F x y = traceOverlap lam F y x := by
  exact congrArg Complex.re (Matrix.trace_mul_comm _ _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem traceOverlap_nonneg (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    0 ≤ traceOverlap lam F x y := by
  rw [traceOverlap_eq]
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    (Complex.normSq_nonneg _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The matrix bound is proved from the literal outer products and finite-dimensional
Cauchy--Schwarz; it is not a hypothesis of the final integral estimate. -/
theorem traceOverlap_le (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    traceOverlap lam F x y ≤ density lam F x * density lam F y := by
  rw [traceOverlap_eq, density_eq, density_eq]
  calc
    _ ≤ Real.exp (-Real.pi * lam * ‖x‖ ^ 2) * Real.exp (-Real.pi * lam * ‖y‖ ^ 2) *
        (ProjectiveProjector.normSq (F x) * ProjectiveProjector.normSq (F y)) := by
      gcongr
      exact ProjectiveProjector.normSq_hermitianProduct_le _ _
    _ = _ := by ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The square modulus of the phased scalar correlation is exactly the matrix trace. -/
theorem correlation_norm_sq (cs : ComplexStructure V) (lam : ℝ)
    (F : V → Fin d → ℂ) (h x : V) :
    ‖correlation cs lam F h x‖ ^ 2 =
      traceOverlap lam F (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h) := by
  have hs : ‖x + (1 / 2 : ℝ) • h‖ ^ 2 + ‖x - (1 / 2 : ℝ) • h‖ ^ 2 =
      2 * (‖x‖ ^ 2 + ‖h‖ ^ 2 / 4) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul]
    norm_num
    ring
  have hre : ((Real.pi : ℂ) * Complex.I * (lam : ℂ) * (⟪x, cs.J h⟫ : ℂ) -
      (Real.pi : ℂ) * (lam : ℂ) * ((‖x‖ : ℂ) ^ 2 + (‖h‖ : ℂ) ^ 2 / 4)).re =
      -Real.pi * lam * (‖x‖ ^ 2 + ‖h‖ ^ 2 / 4) := by
    simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.div_ofNat_re, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
      sub_zero, zero_sub]
    ring
  rw [correlation, norm_mul, mul_pow, Complex.norm_exp, hre,
    ← Real.exp_nat_mul, traceOverlap_symm, traceOverlap_eq, Complex.normSq_eq_norm_sq]
  rw [← Real.exp_add]
  congr 2
  norm_num
  nlinarith [congrArg (fun t : ℝ => (-Real.pi * lam) * t) hs]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Orthogonality and `J² = -1` identify the two Gaussian centers. -/
theorem rotated_shift_norm_sq (cs : ComplexStructure V) {lam : ℝ} (hlam : lam ≠ 0)
    (h ξ : V) :
    ‖ξ - lam • cs.J h‖ ^ 2 = lam ^ 2 * ‖h + (1 / lam) • cs.J ξ‖ ^ 2 := by
  have he : cs.J (ξ - lam • cs.J h) = lam • (h + (1 / lam) • cs.J ξ) := by
    simp [map_sub, map_smul, cs.J_sq, smul_add, smul_smul, hlam, add_comm]
  have hn := congrArg (fun z : V => ‖z‖ ^ 2) he
  simpa only [cs.norm_J, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using hn

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- At zero displacement the phased correlation is the actual trace density. -/
theorem correlation_zero (cs : ComplexStructure V) (lam : ℝ)
    (F : V → Fin d → ℂ) (x : V) :
    correlation cs lam F 0 x = (density lam F x : ℂ) := by
  have hself : ProjectiveProjector.hermitianProduct (F x) (F x) =
      (ProjectiveProjector.normSq (F x) : ℂ) := by
    simp only [ProjectiveProjector.hermitianProduct, ProjectiveProjector.normSq,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  simp only [correlation, map_zero, inner_zero_right, norm_zero, Complex.ofReal_zero,
    zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, mul_zero, zero_sub, smul_zero,
    sub_zero, hself, density_eq, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, neg_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_correlation (cs : ComplexStructure V) (lam : ℝ)
    {F : V → Fin d → ℂ} (hF : Continuous F) (h : V) :
    Continuous (correlation cs lam F h) := by
  unfold correlation ProjectiveProjector.hermitianProduct
  have hsum : Continuous (fun x : V =>
      ∑ i, conj (F (x - (1 / 2 : ℝ) • h) i) * F (x + (1 / 2 : ℝ) • h) i) := by
    apply continuous_finset_sum
    intro i hi
    exact (continuous_star.comp ((continuous_apply i).comp
      (hF.comp (continuous_id.sub continuous_const)))).mul
        ((continuous_apply i).comp (hF.comp (continuous_id.add continuous_const)))
  exact (by fun_prop : Continuous (fun x : V =>
    Complex.exp ((Real.pi : ℂ) * Complex.I * (lam : ℂ) * (⟪x, cs.J h⟫ : ℂ) -
      (Real.pi : ℂ) * (lam : ℂ) * ((‖x‖ : ℂ) ^ 2 + (‖h‖ : ℂ) ^ 2 / 4)))).mul hsum

/-- The second Gaussian correlation identity follows from the actual first Fourier
identity and the three analytic hypotheses needed for integrable inversion. -/
theorem correlation_integral_eq (cs : ComplexStructure V) {lam : ℝ} (hlam : 0 < lam)
    (F : V → Fin d → ℂ) (h : V)
    (hc : Continuous (correlation cs lam F h))
    (hk : Integrable (correlation cs lam F h))
    (hhat : Integrable (𝓕 (correlation cs lam F h)))
    (hFourier : ∀ ξ, 𝓕 (correlation cs lam F h) ξ = deconvolved lam F ξ *
      (Real.exp (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ)) :
    (∫ x, traceOverlap lam F (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) =
      ∫ ξ, ‖deconvolved lam F ξ‖ ^ 2 *
        Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) := by
  simp_rw [← correlation_norm_sq cs lam F h]
  rw [ParsevalL1.integral_norm_sq_eq hc hk hhat]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [hFourier, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul,
    rotated_shift_norm_sq cs hlam.ne']
  congr 2
  field_simp
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_density (lam : ℝ) {F : V → Fin d → ℂ} (hF : Continuous F) :
    Continuous (density lam F) := by
  simp_rw [funext (density_eq lam F)]
  unfold ProjectiveProjector.normSq
  fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_traceOverlap (lam : ℝ) {F : V → Fin d → ℂ} (hF : Continuous F) :
    Continuous (fun p : V × V => traceOverlap lam F p.1 p.2) := by
  have he : (fun p : V × V => traceOverlap lam F p.1 p.2) =
      (fun p : V × V =>
        Real.exp (-Real.pi * lam * ‖p.1‖ ^ 2) * Real.exp (-Real.pi * lam * ‖p.2‖ ^ 2) *
          Complex.normSq (ProjectiveProjector.hermitianProduct (F p.1) (F p.2))) := by
    funext p
    exact traceOverlap_eq lam F p.1 p.2
  rw [he]
  unfold ProjectiveProjector.hermitianProduct
  have hsum : Continuous (fun p : V × V => ∑ i, conj (F p.1 i) * F p.2 i) := by
    apply continuous_finset_sum
    intro i hi
    exact (continuous_star.comp ((continuous_apply i).comp (hF.comp continuous_fst))).mul
      ((continuous_apply i).comp (hF.comp continuous_snd))
  exact (by fun_prop : Continuous (fun p : V × V =>
    Real.exp (-Real.pi * lam * ‖p.1‖ ^ 2) * Real.exp (-Real.pi * lam * ‖p.2‖ ^ 2))).mul
      (Complex.continuous_normSq.comp hsum)

theorem integrable_traceOverlap (lam : ℝ) {F : V → Fin d → ℂ}
    (hF : Continuous F) (hb : Integrable (density lam F)) :
    Integrable (fun p : V × V => traceOverlap lam F p.1 p.2)
      ((volume : Measure V).prod volume) := by
  apply (hb.mul_prod hb).mono' (continuous_traceOverlap lam hF).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (traceOverlap_nonneg lam F p.1 p.2)]
  exact traceOverlap_le lam F p.1 p.2

/-- The center and displacement change of variables preserves the double integral. -/
theorem integral_midpoint_eq {q : V → V → ℝ}
    (hq : Integrable (fun p : V × V => q p.1 p.2)
      ((volume : Measure V).prod volume)) :
    (∫ h, ∫ x, q (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) =
      ∫ p : V × V, q p.1 p.2 ∂((volume : Measure V).prod volume) := by
  have hshift : Integrable (fun p : V × V => q (p.1 + p.2) p.2)
      ((volume : Measure V).prod volume) := by
    exact ((measurePreserving_add_prod volume volume).integrable_comp
      hq.aestronglyMeasurable).2 hq
  have htranslate (h : V) :
      (∫ x, q (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) =
        ∫ x, q (x + h) x := by
    have ht := integral_add_right_eq_self (μ := (volume : Measure V))
      (fun x => q (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) ((1 / 2 : ℝ) • h)
    rw [← ht]
    apply integral_congr_ae
    filter_upwards with x
    congr 1 <;> module
  simp_rw [htranslate]
  calc
    (∫ h, ∫ x, q (x + h) x) = ∫ x, ∫ h, q (h + x) x := by
      simpa only [add_comm] using
        (integral_integral_swap (f := fun h x : V => q (h + x) x) hshift)
    _ = ∫ x, ∫ y, q y x := by
      apply integral_congr_ae
      filter_upwards with x
      exact integral_add_right_eq_self (μ := (volume : Measure V)) (fun y => q y x) x
    _ = _ := (integral_prod_symm _ hq).symm

/-- Integrating the actual matrix overlap in both center and displacement costs
at most the square of the total trace. -/
theorem integral_traceOverlap_midpoint_le (lam : ℝ) {F : V → Fin d → ℂ}
    (hF : Continuous F) (hb : Integrable (density lam F)) :
    (∫ h, ∫ x, traceOverlap lam F (x + (1 / 2 : ℝ) • h) (x - (1 / 2 : ℝ) • h)) ≤
      (∫ x, density lam F x) ^ 2 := by
  rw [integral_midpoint_eq (integrable_traceOverlap lam hF hb)]
  calc
    _ ≤ ∫ p : V × V, density lam F p.1 * density lam F p.2
        ∂((volume : Measure V).prod volume) := by
      exact integral_mono (integrable_traceOverlap lam hF hb) (hb.mul_prod hb)
        (fun p => traceOverlap_le lam F p.1 p.2)
    _ = (∫ x, density lam F x) ^ 2 := by rw [integral_prod_mul, pow_two]

private theorem integrable_shifted_product {a g : V → ℝ} (ha : Integrable a)
    (hg : Integrable g) {c : V → V} (hc : Measurable c) :
    Integrable (fun p : V × V => a p.1 * g (p.2 + c p.1))
      ((volume : Measure V).prod volume) := by
  have hshear : MeasurePreserving (fun p : V × V => (p.1, p.2 + c p.1))
      ((volume : Measure V).prod volume) ((volume : Measure V).prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.add (hc.comp measurable_fst))
      (Filter.Eventually.of_forall (fun x => map_add_right_eq_self volume (c x)))
  exact (hshear.integrable_comp (ha.mul_prod hg).aestronglyMeasurable).2 (ha.mul_prod hg)

/-- The Gaussian mass in real dimension `2*n`, with the paper's `π` convention. -/
theorem integral_gaussian (n : ℕ) (hdim : Module.finrank ℝ V = 2 * n)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : V, Real.exp (-Real.pi * lam * ‖x‖ ^ 2)) = (lam ^ n)⁻¹ := by
  have harg : -Real.pi * lam = -(Real.pi * lam) := by ring
  simp_rw [harg]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos Real.pi_pos hlam), hdim]
  have hd : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  rw [hd, Real.rpow_natCast]
  have hp : Real.pi / (Real.pi * lam) = lam⁻¹ := by
    field_simp
  rw [hp, inv_pow]

/-- Tonelli/Fubini and translation give the exact total mass of the spectral Gaussian. -/
theorem spectral_total_integral (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {D : V → ℂ} (hD : Integrable (fun ξ => ‖D ξ‖ ^ 2)) :
    (∫ h, ∫ ξ, ‖D ξ‖ ^ 2 * Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2)) =
      (lam ^ n)⁻¹ * ∫ ξ, ‖D ξ‖ ^ 2 := by
  have hg : Integrable (fun x : V => Real.exp (-Real.pi * lam * ‖x‖ ^ 2)) := by
    have hsg : Integrable (fun x : V => Real.exp (-(Real.pi * lam) * ‖x‖ ^ 2)) :=
      (GaussianSchwartz.realGaussianSchwartz (V := V) (Real.pi * lam)
        (mul_pos Real.pi_pos hlam)).integrable (μ := (volume : Measure V))
    simpa only [neg_mul] using hsg
  have hi := integrable_shifted_product hD hg
    (show Measurable (fun ξ : V => (1 / lam) • cs.J ξ) from
      (continuous_const.smul cs.J.continuous).measurable)
  rw [← integral_integral_swap hi]
  calc
    _ = ∫ ξ, ‖D ξ‖ ^ 2 * (lam ^ n)⁻¹ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [integral_const_mul]
      congr 1
      calc
        (∫ h, Real.exp (-Real.pi * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2)) =
            ∫ h : V, Real.exp (-Real.pi * lam * ‖h‖ ^ 2) :=
          integral_add_right_eq_self (μ := (volume : Measure V))
            (fun h : V => Real.exp (-Real.pi * lam * ‖h‖ ^ 2)) ((1 / lam) • cs.J ξ)
        _ = _ := integral_gaussian n hdim hlam
    _ = _ := by rw [integral_mul_const]; ring

/-- The sharp `L²` estimate in Lemma 20.9, derived from its first transform identity,
Parseval, translation invariance and the actual matrix Cauchy--Schwarz bound. -/
theorem deconvolved_norm_sq_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {F : V → Fin d → ℂ} (hF : Continuous F) (hb : Integrable (density lam F))
    (hD : Integrable (fun ξ => ‖deconvolved lam F ξ‖ ^ 2))
    (hc : ∀ h, Continuous (correlation cs lam F h))
    (hk : ∀ h, Integrable (correlation cs lam F h))
    (hhat : ∀ h, Integrable (𝓕 (correlation cs lam F h)))
    (hFourier : ∀ h ξ, 𝓕 (correlation cs lam F h) ξ = deconvolved lam F ξ *
      (Real.exp (-Real.pi * ‖ξ - lam • cs.J h‖ ^ 2 / (2 * lam)) : ℂ)) :
    (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) ≤ lam ^ n * (∫ x, density lam F x) ^ 2 := by
  have hcor (h : V) := correlation_integral_eq cs hlam F h (hc h) (hk h) (hhat h)
    (hFourier h)
  have hbound : (lam ^ n)⁻¹ * (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) ≤
      (∫ x, density lam F x) ^ 2 := by
    rw [← spectral_total_integral cs n hdim hlam hD]
    simp_rw [← hcor]
    exact integral_traceOverlap_midpoint_le lam hF hb
  calc
    (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2) =
        lam ^ n * ((lam ^ n)⁻¹ * (∫ ξ, ‖deconvolved lam F ξ‖ ^ 2)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hlam.ne'), one_mul]
    _ ≤ lam ^ n * (∫ x, density lam F x) ^ 2 :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hlam.le _)

end
end SedenionicHopf.GaussianCorrelationConsequences
