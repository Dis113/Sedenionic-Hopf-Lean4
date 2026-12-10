import SedenionicHopf.Chapter20GaussianCorrelation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Improved Gaussian window in Corollary 20.9a

The two coherent factors can be integrated exactly against the output
Gaussian. At zero frequency and zero displacement the pair kernel is again
a coherent exponential. This gives a rescaled inner product with the input.
Cauchy-Schwarz and the quadratic Young inequality then give the contraction
estimate directly for the literal vector lift, in every target dimension.
-/

namespace SedenionicHopf.BargmannWindowMass

open MeasureTheory Filter BargmannLift GaussianCorrelationConsequences
open scoped RealInnerProductSpace FourierTransform ComplexConjugate BigOperators

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {d : ℕ}

local instance (T : ℝ) : SigmaFinite (ballMeasure (V := V) T) := by
  unfold ballMeasure
  infer_instance

/-- Reproduction of a coherent exponential by the Gaussian pair kernel. -/
theorem scaled_kernel_zero (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam) (u w : V) :
    ((lam ^ n : ℝ) : ℂ) * 𝓕 (BargmannKernel.pairKernel cs lam 0 u w) 0 =
      BargmannIntegral.coherent cs (lam⁻¹ • u) w := by
  have hexp : -(Module.finrank ℝ V : ℝ) / 2 = -(n : ℝ) := by rw [hdim]; push_cast; ring
  have hL : ((lam ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hlam n).ne'
  rw [BargmannKernel.fourier_pairKernel_zero cs hlam, hexp, Real.rpow_neg hlam.le,
    Real.rpow_natCast, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hL, one_mul,
    smul_zero, sub_zero, cs.norm_J, BargmannIntegral.coherent, cs.hermitian_smul_left]
  have hskew : ⟪w, cs.J u⟫ = -⟪u, cs.J w⟫ := by
    rw [cs.inner_J_right w u, real_inner_comm (cs.J w) u]
  have hRe : ‖u + w‖ ^ 2 - ‖w - u‖ ^ 2 = 4 * ⟪u, w⟫ := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm w u]
    ring
  have hIm : ⟪u + w, cs.J (w - u)⟫ = 2 * ⟪u, cs.J w⟫ := by
    rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, cs.inner_self_J,
      cs.inner_self_J, hskew]
    ring
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, hRe, hIm,
    ComplexStructure.hermitian]
  push_cast
  ring

private theorem scaled_pair (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure V} [SigmaFinite μ] {g : V → ℂ} (hg : Integrable g μ)
    {T : ℝ} (hT : ∀ᵐ w ∂μ, ‖w‖ ≤ T) :
    Integrable (fun u => conj (g u) * BargmannIntegral.scalar cs μ g (lam⁻¹ • u)) μ ∧
    ((lam ^ n : ℝ) : ℂ) * 𝓕 (BargmannPairIntegral.integratedPair cs lam μ g g 0) 0 =
      ∫ u, conj (g u) * BargmannIntegral.scalar cs μ g (lam⁻¹ • u) ∂μ := by
  let k := fun p : V × V => BargmannKernel.pairKernel cs lam 0 p.1 p.2
  let f := fun p : V × V => ((lam ^ n : ℝ) : ℂ) *
    (𝓕 (k p) 0 * BargmannPairIntegral.inputPair g g p)
  have hf : Integrable f (μ.prod μ) :=
    (FourierParameterIntegral.integrable_fourier_parameter_mul
      (k := k) (g := BargmannPairIntegral.inputPair g g)
      (BargmannPairIntegral.integrable_pair_product cs hlam hg hg hT 0) 0).const_mul _
  have hi : (fun u => ∫ w, f (u, w) ∂μ) =
      fun u => conj (g u) * BargmannIntegral.scalar cs μ g (lam⁻¹ • u) := by
    funext u
    rw [BargmannIntegral.scalar, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    dsimp only [f, k, BargmannPairIntegral.inputPair]
    rw [← mul_assoc, scaled_kernel_zero cs n hdim hlam]
    ring
  constructor
  · rw [← hi]
    exact hf.integral_prod_left
  · rw [BargmannPairIntegral.fourier_integratedPair cs hlam hg hg hT, ← integral_const_mul]
    exact (integral_prod f hf).trans (congrArg (fun g : V → ℂ => ∫ u, g u ∂μ) hi)

/-- Exact rescaled inner product giving the Gaussian mass of the lift. -/
theorem scaled_mass_eq (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) :
    ((lam ^ n : ℝ) : ℂ) * ((∫ x, density lam (lift cs T G) x : ℝ) : ℂ) =
      ∫ w, ProjectiveProjector.hermitianProduct (weightedInput G w)
        (lift cs T G (lam⁻¹ • w)) ∂ballMeasure T := by
  have hzero : 𝓕 (correlation cs lam (lift cs T G) 0) 0 =
      ((∫ x, density lam (lift cs T G) x : ℝ) : ℂ) := by
    simp [Real.fourierIntegral_eq, correlation_zero, integral_complex_ofReal]
  rw [← hzero, lift, BargmannCorrelation.fourier_correlation_eq_sum cs hlam
    (integrable_weightedInput hG) (ae_norm_le_ball T), Finset.mul_sum]
  have hpair := fun j => scaled_pair cs n hdim hlam
    (integrable_weightedInput hG j) (ae_norm_le_ball T)
  simp only [ProjectiveProjector.hermitianProduct, BargmannIntegral.vector]
  rw [integral_finset_sum _ (fun j _ => (hpair j).1)]
  exact Finset.sum_congr rfl (fun j _ => (hpair j).2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem young_density (lam L : ℝ) (F : V → Fin d → ℂ) (x : V)
    (u : Fin d → ℂ) {a : ℝ} (ha : Real.exp (Real.pi * lam * ‖x‖ ^ 2) *
        ProjectiveProjector.normSq u ≤ a) :
    2 * L * ‖ProjectiveProjector.hermitianProduct u (F x)‖ ≤
      density lam F x + L ^ 2 * a := by
  have ha0 : 0 ≤ a :=
    (mul_nonneg (Real.exp_pos _).le (ProjectiveProjector.normSq_nonneg _)).trans ha
  have hb := density_nonneg lam F x
  have hprod : ‖ProjectiveProjector.hermitianProduct u (F x)‖ ^ 2 ≤ density lam F x * a := by
    calc
      _ ≤ ProjectiveProjector.normSq u * ProjectiveProjector.normSq (F x) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact ProjectiveProjector.normSq_hermitianProduct_le _ _
      _ = density lam F x * (Real.exp (Real.pi * lam * ‖x‖ ^ 2) *
            ProjectiveProjector.normSq u) := by
        rw [density_eq, neg_mul, neg_mul, Real.exp_neg]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hb
  apply le_of_sq_le_sq _ (add_nonneg hb (mul_nonneg (sq_nonneg L) ha0))
  nlinarith only [mul_le_mul_of_nonneg_left hprod (sq_nonneg L),
    sq_nonneg (density lam F x - L ^ 2 * a)]

/-- Weighted contraction on the input ball. The integrable majorant may
be the actual weighted squared length of the input. -/
theorem integral_density_le_of_input_bound (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {lam : ℝ} (hlam : 0 < lam)
    {T : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T))
    {a : V → ℝ} (ha : Integrable a (ballMeasure T))
    (hbound : ∀ᵐ w ∂ballMeasure T, Real.exp (Real.pi * lam * ‖lam⁻¹ • w‖ ^ 2) *
      ProjectiveProjector.normSq (weightedInput G w) ≤ a w) :
    (∫ x, density lam (lift cs T G) x) ≤ ∫ w, a w ∂ballMeasure T := by
  let F := lift cs T G
  let L := lam ^ n
  let b := density lam F
  let p := fun w => ProjectiveProjector.hermitianProduct (weightedInput G w) (F (lam⁻¹ • w))
  have hL : 0 < L := pow_pos hlam n
  have hb : 0 ≤ ∫ x, b x := integral_nonneg (density_nonneg lam F)
  have hi : Integrable (fun w : V => b (lam⁻¹ • w)) :=
    (Chapter20GaussianCorrelation.integrable_density cs hlam hG).comp_smul (inv_ne_zero hlam.ne')
  have hm : ‖∫ w, p w ∂ballMeasure T‖ = L * ∫ x, b x := by
    dsimp only [p, F]
    rw [← scaled_mass_eq cs n hdim hlam hG, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL.le hb)]
  have hd : (∫ w, b (lam⁻¹ • w) ∂ballMeasure T) ≤ L ^ 2 * ∫ x, b x := by
    calc
      _ ≤ ∫ w, b (lam⁻¹ • w) :=
        setIntegral_le_integral hi (Eventually.of_forall (fun w => density_nonneg lam F _))
      _ = _ := by
        rw [Measure.integral_comp_inv_smul_of_nonneg volume b hlam.le, hdim,
          smul_eq_mul, Nat.mul_comm 2 n, pow_mul]
  have hineq : 2 * L * (L * ∫ x, b x) ≤
      L ^ 2 * (∫ x, b x) + L ^ 2 * ∫ w, a w ∂ballMeasure T := by
    calc
      _ = 2 * L * ‖∫ w, p w ∂ballMeasure T‖ := by rw [hm]
      _ ≤ 2 * L * ∫ w, ‖p w‖ ∂ballMeasure T :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ w, 2 * L * ‖p w‖ ∂ballMeasure T := (integral_const_mul _ _).symm
      _ ≤ ∫ w, (b (lam⁻¹ • w) + L ^ 2 * a w) ∂ballMeasure T := by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun w => by positivity))
          (hi.integrableOn.add (ha.const_mul _))
        filter_upwards [hbound] with w hw
        exact young_density lam L F _ _ hw
      _ ≤ _ := by
        have hir : Integrable (fun w : V => b (lam⁻¹ • w)) (ballMeasure T) := hi.integrableOn
        rw [integral_add hir (ha.const_mul (L ^ 2)), integral_const_mul]
        exact add_le_add hd le_rfl
  apply (mul_le_mul_left (pow_pos hL 2)).mp
  change L ^ 2 * (∫ x, b x) ≤ _
  linarith only [hineq]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem input_bound {lam M : ℝ} (hlam : 0 < lam)
    (G : V → Fin d → ℂ) (w : V)
    (hw : ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M) :
    Real.exp (Real.pi * lam * ‖lam⁻¹ • w‖ ^ 2) *
      ProjectiveProjector.normSq (weightedInput G w) ≤
        M ^ 2 * Real.exp (-Real.pi * ((lam - 1) / lam) * ‖w‖ ^ 2) := by
  have hwg : weightedInput G w = (Real.exp (-Real.pi * ‖w‖ ^ 2) : ℂ) • G w := rfl
  have hnorm : ProjectiveProjector.normSq (G w) = ‖toEuclidean (G w)‖ ^ 2 :=
    ProjectiveProjector.normSq_eq_euclidean_norm_sq _
  rw [hwg, ProjectiveProjector.normSq_smul, hnorm, Complex.normSq_eq_norm_sq,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ = (‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2)) ^ 2 *
        Real.exp (-Real.pi * ((lam - 1) / lam) * ‖w‖ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm _ (‖toEuclidean (G w)‖ ^ 2),
        mul_left_comm, mul_assoc (‖toEuclidean (G w)‖ ^ 2), ← Real.exp_add, ← Real.exp_add]
      congr 2
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
      (Real.exp_pos _).le

/-- Improved mass bound for every Gaussian parameter greater than one. -/
theorem integral_density_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T))
    (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    {lam : ℝ} (hlam : 1 < lam) :
    (∫ x, density lam (lift cs T G) x) ≤ lam ^ n * M ^ 2 * ((lam - 1) ^ n)⁻¹ := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hs : 0 < (lam - 1) / lam := div_pos (sub_pos.mpr hlam) hpos
  have hg : Integrable (fun w : V => Real.exp (-Real.pi * ((lam - 1) / lam) * ‖w‖ ^ 2)) := by
    simpa only [zero_mul, add_zero, neg_mul] using
      GaussianLinearSource.integrable_exp_neg_sq_add_norm (V := V)
        (a := Real.pi * ((lam - 1) / lam)) (mul_pos Real.pi_pos hs) 0
  calc
    _ ≤ ∫ w : V, M ^ 2 * Real.exp (-Real.pi * ((lam - 1) / lam) * ‖w‖ ^ 2)
        ∂ballMeasure T := by
      apply integral_density_le_of_input_bound cs n hdim hpos hG (hg.const_mul _).integrableOn
      filter_upwards [hM] with w hw
      exact input_bound hpos G w hw
    _ ≤ ∫ w : V, M ^ 2 * Real.exp (-Real.pi * ((lam - 1) / lam) * ‖w‖ ^ 2) :=
      setIntegral_le_integral (hg.const_mul _) (Eventually.of_forall
        (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    _ = _ := by
      rw [integral_const_mul, integral_gaussian n hdim hs, div_pow, inv_div, div_eq_mul_inv]
      ring

/-- Corollary 20.9a, with the parameter-dependent and uniform constants.
The input and the deconvolved transform are the same as in Lemma 20.9. -/
theorem window_deconvolved_norm_sq_integral_le (cs : ComplexStructure V) (n : ℕ)
    (hdim : Module.finrank ℝ V = 2 * n) {T M S : ℝ} {G : V → Fin d → ℂ}
    (hG : ∀ j, Integrable (fun w => G w j) (ballMeasure T)) (hT0 : 0 ≤ T)
    (hM0 : 0 ≤ M) (hM : ∀ᵐ w ∂ballMeasure T,
      ‖toEuclidean (G w)‖ * Real.exp (-Real.pi * ‖w‖ ^ 2 / 2) ≤ M)
    (hS : 1 ≤ S) :
    (∫ ξ, ‖deconvolved (1 + (S ^ 2)⁻¹) (lift cs T G) ξ‖ ^ 2) ≤
      (4 * (1 + (S ^ 2)⁻¹) ^ 3) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 ∧
    (4 * (1 + (S ^ 2)⁻¹) ^ 3) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 ≤
      (32 : ℝ) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
  let lam := 1 + (S ^ 2)⁻¹
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hLam : 1 < lam := lt_add_of_pos_right _ (inv_pos.mpr (pow_pos hS0 2))
  have hpos : 0 < lam := zero_lt_one.trans hLam
  have hLamLe : lam ≤ 2 := by
    have hInv := (inv_le_one₀ (pow_pos hS0 2)).2 (one_le_pow₀ hS)
    dsimp only [lam]
    linarith
  constructor
  · have hb0 : 0 ≤ ∫ x, density lam (lift cs T G) x :=
      integral_nonneg (density_nonneg _ _)
    have hb := integral_density_le cs n hdim hG hM hLam
    rw [show lam - 1 = (S ^ 2)⁻¹ by dsimp [lam]; ring, inv_pow, inv_inv] at hb
    refine (Chapter20GaussianCorrelation.deconvolved_norm_sq_integral_le
      cs n hdim hpos hG hT0).trans ?_
    calc
      _ ≤ lam ^ n * (lam ^ n * M ^ 2 * (S ^ 2) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 2) (pow_pos hpos n).le
      _ = (4 * lam ^ 3) ^ n * M ^ 4 * ((S ^ 2 / 2) ^ n) ^ 2 := by
        have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
        have h3 : (lam ^ 3) ^ n = (lam ^ n) ^ 3 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
        rw [mul_pow 4, h4, h3, div_pow]
        field_simp
        ring
  · have h32 : 4 * lam ^ 3 ≤ (32 : ℝ) := by
      have hc := pow_le_pow_left₀ hpos.le hLamLe 3
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h32 n) (pow_nonneg hM0 4)) (sq_nonneg _)

end
end SedenionicHopf.BargmannWindowMass
