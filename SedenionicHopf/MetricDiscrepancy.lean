import SedenionicHopf.ProjectiveMetric
import SedenionicHopf.EuclideanWirtinger

/-!
# The Hilbert--Schmidt discrepancy of the intrinsic projective metric

The normalized mixed Hessian of the error potential of a local lift is a
Hermitian form. Its diagonal equals the directional metric minus the
squared length. Polarization identifies the form from the diagonal alone,
so its entries and their Hilbert--Schmidt norm are intrinsic.
-/

namespace SedenionicHopf.MetricDiscrepancy

open Complex Metric Set Filter
open scoped ComplexConjugate Topology
open EuclideanWirtinger UniformProjectiveChart ProjectiveHolomorphic ProjectiveMetric
  MixedComplexHessian ControlledHolomorphicGauge FubiniStudyHessian HermitianTraceBound

noncomputable section

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {x : Source n}

private def liftForm (F : Source n → Source d) (x u : Source n) : Source n →L[ℂ] ℂ :=
  (Real.pi : ℂ)⁻¹ • CauchyProjectionError.barDerivative
    (fun z : ℂ => WirtingerCovector.covector (potentialError F) (x + z • u)) 0

private theorem liftForm_spec {U : Set (Source n)} {F : Source n → Source d}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y)
    (hx : x ∈ U) :
    (∀ u w, mixedHessian (potentialError F) x u w = (Real.pi : ℂ) * liftForm F x u w) ∧
    (∀ u w, liftForm F x u w = conj (liftForm F x w u)) ∧
    ∀ u, liftForm F x u u = ((projectiveDirectionalMetric f x u - ‖u‖ ^ 2 : ℝ) : ℂ) := by
  have hv := (contDiffOn_potentialError hF h0).contDiffAt (hU.mem_nhds hx)
  have hB (u w : Source n) : liftForm F x u w =
      (Real.pi : ℂ)⁻¹ * mixedHessian (potentialError F) x u w := by
    simp only [liftForm, ContinuousLinearMap.smul_apply, smul_eq_mul]
    congr 1
    simpa only [zero_smul, add_zero] using barDerivative_affine_line_covector_apply
      (x := x) (u := u) (z := 0) (by simpa only [zero_smul, add_zero] using hv) w
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨fun u w => ?_, fun u w => ?_, fun u => ?_⟩
  · rw [hB, mul_inv_cancel_left₀ hp]
  · rw [hB, hB, map_mul, map_inv₀, conj_ofReal, ← mixedHessian_conj_symm hv]
  · rw [hB, mixedHessian_potentialError_self hU hF h0 hx,
      projectiveDirectionalMetric_eq_of_lift hU hx hF.differentiableOn h0 hrep,
      ofReal_mul, inv_mul_cancel_left₀ hp]

/-- The discrepancy form, conjugate linear in the first direction and
complex linear in the second, in the canonical chart at the base point. -/
def form (f : Source n → Projectivization ℂ (Source d)) (x u : Source n) :
    Source n →L[ℂ] ℂ := liftForm (canonicalLift f x) x u

private theorem form_spec (hf : HasHolomorphicLiftAt f x) :
    (∀ u w, form f x u w = conj (form f x w u)) ∧
    ∀ u, form f x u u = ((projectiveDirectionalMetric f x u - ‖u‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, hU, hx, hF, h0, hrep⟩ := exists_canonicalLift_neighborhood hf
  exact (liftForm_spec hU
    (FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hF) h0 hrep hx).2

theorem form_self (hf : HasHolomorphicLiftAt f x) (u : Source n) :
    form f x u u = ((projectiveDirectionalMetric f x u - ‖u‖ ^ 2 : ℝ) : ℂ) :=
  (form_spec hf).2 u

theorem form_conj_symm (hf : HasHolomorphicLiftAt f x) (u w : Source n) :
    form f x u w = conj (form f x w u) := (form_spec hf).1 u w

private theorem polar (B : Source n → Source n →L[ℂ] ℂ) (q : Source n → ℝ)
    (hs : ∀ u w, B u w = conj (B w u)) (hq : ∀ u, B u u = (q u : ℂ))
    (u w : Source n) :
    B u w = ((q (u + w) - q (u - w)) / 4 : ℝ) -
      I * (((q (u + I • w) - q (u - I • w)) / 4 : ℝ) : ℂ) := by
  have hadd (a b c : Source n) : B (a + b) c = B a c + B b c := by
    rw [hs, map_add, map_add, ← hs, ← hs]
  have hsub (a b c : Source n) : B (a - b) c = B a c - B b c := by
    rw [hs, map_sub, map_sub, ← hs, ← hs]
  have hsmul (a : ℂ) (b c : Source n) : B (a • b) c = conj a * B b c := by
    rw [hs, map_smul, smul_eq_mul, map_mul, ← hs]
  have hq' (v : Source n) : q v = (B v v).re := by rw [hq, ofReal_re]
  have hr : (B w u).re = (B u w).re := by simpa using congrArg Complex.re (hs w u)
  have hi : (B w u).im = -(B u w).im := by simpa using congrArg Complex.im (hs w u)
  apply Complex.ext <;> simp only [hq', hadd, hsub, hsmul, map_add, map_sub, map_smul,
    smul_eq_mul, add_re, sub_re, add_im, sub_im, mul_re, mul_im, I_re, I_im, conj_re, conj_im,
    ofReal_re, ofReal_im, hr, hi] <;> ring

/-- Every genuine analytic representative has this same normalized mixed
Hessian, including off the diagonal. -/
theorem form_apply_of_lift {U : Set (Source n)} {F : Source n → Source d}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y)
    (hx : x ∈ U) (u w : Source n) :
    mixedHessian (potentialError F) x u w = (Real.pi : ℂ) * form f x u w := by
  have hf : HasHolomorphicLiftAt f x := ⟨U, hU, hx, F, hF.differentiableOn, h0, hrep⟩
  obtain ⟨hB, hs, hq⟩ := liftForm_spec hU hF h0 hrep hx
  rw [hB, polar _ _ hs hq, polar _ _ (form_conj_symm hf) (form_self hf)]

/-- The literal Hilbert--Schmidt norm of the error matrix in the complex
orthonormal coordinate basis. -/
def hs (f : Source n → Projectivization ℂ (Source d)) (x : Source n) : ℝ :=
  Real.sqrt (∑ j : Fin n, ∑ k : Fin n,
    ‖form f x (EuclideanSpace.single j (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ))‖ ^ 2)

theorem hs_nonneg (f : Source n → Projectivization ℂ (Source d)) (x : Source n) :
    0 ≤ hs f x := Real.sqrt_nonneg _

theorem continuousOn_form {s : Set (Source n)} (hf : ∀ x ∈ s, HasHolomorphicLiftAt f x)
    (u w : Source n) : ContinuousOn (fun x => form f x u w) s := by
  have hc (v : Source n) :
      ContinuousOn (fun x => projectiveDirectionalMetric f x v - ‖v‖ ^ 2) s := by
    apply ContinuousOn.sub _ continuousOn_const
    intro x hx
    obtain ⟨U, hU, hxU, F, hF, h0, hrep⟩ := hf x hx
    have ha := AnalyticMetricDeficit.analyticAt_directionalMetric
      (FiniteDimensionalHolomorphic.analyticAt_of_differentiableOn hU hF hxU) (h0 x hxU) v
    apply ContinuousAt.continuousWithinAt
    apply ha.continuousAt.congr
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (projectiveDirectionalMetric_eq_of_lift hU hy hF h0 hrep v).symm
  have hd (a b : Source n) := Complex.continuous_ofReal.comp_continuousOn
    (((hc a).sub (hc b)).div_const 4)
  apply ((hd (u+w) (u-w)).sub (continuousOn_const.mul (hd (u+I • w) (u-I • w)))).congr
  intro x hx
  exact polar _ _ (form_conj_symm (hf x hx)) (form_self (hf x hx)) u w

theorem continuousOn_hs {s : Set (Source n)} (hf : ∀ x ∈ s, HasHolomorphicLiftAt f x) :
    ContinuousOn (hs f) s :=
  (continuousOn_finset_sum _ fun _ _ =>
    continuousOn_finset_sum _ fun _ _ => (continuousOn_form hf _ _).norm.pow 2).sqrt

private theorem coordinate_decomposition (v : Source n) :
    v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℂ) := by
  ext k
  change v k = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) k)
    (∑ l : Fin n, v l • EuclideanSpace.single l (1 : ℂ))
  rw [map_sum]
  simp [PiLp.projₗ, EuclideanSpace.single_apply]

private theorem norm_apply_le (A : Source n →L[ℂ] ℂ) (v : Source n) (hv : ‖v‖ ≤ 1) :
    ‖A v‖ ≤ Real.sqrt (∑ k : Fin n, ‖A (EuclideanSpace.single k (1 : ℂ))‖ ^ 2) := by
  let e : Fin n → Source n := fun k => EuclideanSpace.single k 1
  have hsum : v = ∑ k : Fin n, v k • e k := coordinate_decomposition v
  calc
    ‖A v‖ = ‖∑ k : Fin n, v k * A (e k)‖ := by
      conv_lhs => rw [hsum, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ k : Fin n, ‖v k‖ * ‖A (e k)‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ) (fun k => v k * A (e k))
    _ ≤ ‖v‖ * Real.sqrt (∑ k : Fin n, ‖A (e k)‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hv

/-- Two Euclidean Cauchy--Schwarz bounds give the dimension-free
comparison of a matrix coefficient with the Hilbert--Schmidt norm. -/
theorem norm_form_le_hs (hf : HasHolomorphicLiftAt f x)
    (u w : Source n) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖form f x u w‖ ≤ hs f x := by
  rw [form_conj_symm hf u w, norm_conj]
  refine (norm_apply_le (form f x w) u hu).trans (Real.sqrt_le_sqrt ?_)
  apply Finset.sum_le_sum
  intro j _
  rw [form_conj_symm hf w, norm_conj]
  have hk := norm_apply_le (form f x (EuclideanSpace.single j (1 : ℂ))) w hw
  exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (Real.sq_sqrt (by positivity))

theorem abs_directional_le_hs (hf : HasHolomorphicLiftAt f x) (v : Source n)
    (hv : ‖v‖ ≤ 1) : |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ hs f x := by
  have h := norm_form_le_hs hf v v hv hv
  rwa [form_self hf, norm_real, Real.norm_eq_abs] at h

private theorem hs_le_of_entries {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j k : Fin n, ‖form f x (EuclideanSpace.single j (1 : ℂ))
      (EuclideanSpace.single k (1 : ℂ))‖ ≤ δ) :
    hs f x ≤ n * δ := by
  apply (Real.sqrt_le_left (by positivity : 0 ≤ (n : ℝ) * δ)).mpr
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, δ ^ 2 :=
      Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h j k) 2))
    _ = _ := by simp; ring

private theorem norm_form_le_four (hf : HasHolomorphicLiftAt f x)
    {ε : ℝ} (h : ∀ v : Source n, ‖v‖ ≤ 1 → |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ ε)
    (u w : Source n) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖form f x u w‖ ≤ 4 * ε := by
  let q := fun v => projectiveDirectionalMetric f x v - ‖v‖ ^ 2
  have hq (v : Source n) (hv : ‖v‖ ≤ 2) : |q v| ≤ 4 * ε := by
    have hv' : ‖(2 : ℂ)⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_ofNat]
      linarith
    have hsm (a : ℂ) : form f x (a • v) (a • v) = conj a * (a * form f x v v) := by
      rw [form_conj_symm hf, map_smul, smul_eq_mul, map_mul, ← form_conj_symm hf,
        map_smul, smul_eq_mul]
    have hbound := h _ hv'
    rw [← Real.norm_eq_abs, ← norm_real, ← form_self hf, hsm, norm_mul,
      norm_conj, norm_mul, norm_inv, norm_ofNat, form_self hf, norm_real, Real.norm_eq_abs] at hbound
    dsimp [q]
    linarith
  have hp (v : Source n) (hv : ‖v‖ ≤ 1) : |(q (u+v) - q (u-v)) / 4| ≤ 2 * ε := by
    have h₁ := hq (u+v) ((norm_add_le u v).trans (by linarith))
    have h₂ := hq (u-v) ((norm_sub_le u v).trans (by linarith))
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  rw [polar _ q (form_conj_symm hf) (form_self hf)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hiw : ‖I • w‖ ≤ 1 := by simpa only [norm_smul, norm_I, one_mul] using hw
  linarith [hp w hw, hp (I • w) hiw]

theorem hs_le_of_directional (hf : HasHolomorphicLiftAt f x) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v : Source n, ‖v‖ ≤ 1 → |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ ε) :
    hs f x ≤ 4 * (n : ℝ) * ε := by
  rw [show 4 * (n : ℝ) * ε = n * (4 * ε) by ring]
  exact hs_le_of_entries (by positivity) fun _ _ => norm_form_le_four hf h _ _ (by simp) (by simp)

/-- The Hessian estimate required by the Cauchy gauge, without a
contractivity assumption and with a constant independent of both dimensions. -/
theorem norm_mixedHessian_le {U : Set (Source n)} {F : Source n → Source d}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ y ∈ U, F y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y)
    (hx : x ∈ U) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v : Source n, ‖v‖ ≤ 1 → |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ ε)
    (j : Fin n) (w : Source n) :
    ‖mixedHessian (potentialError F) x (EuclideanSpace.single j (1 : ℂ)) w‖ ≤
      4 * Real.pi * ε * ‖w‖ := by
  have hf : HasHolomorphicLiftAt f x := ⟨U, hU, hx, F, hF.differentiableOn, h0, hrep⟩
  let A := (form f x (EuclideanSpace.single j (1 : ℂ))).restrictScalars ℝ
  have hA : ‖A‖ ≤ 4 * ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu =>
      norm_form_le_four hf h _ u (by simp) hu.le
  rw [form_apply_of_lift hU hF h0 hrep hx, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA w) Real.pi_pos.le).trans_eq (by ring)

/-- Test positivity on the coordinate vectors after subtracting their
component along the chosen direction. The argument also works for
vectors strictly inside the unit ball. -/
theorem diagonal_le_trace (B : Source n → Source n →L[ℂ] ℂ)
    (hsym : ∀ u w, B u w = conj (B w u))
    (hp : ∀ u, 0 ≤ (B u u).re) (v : Source n) (hv : ‖v‖ ≤ 1) :
    (B v v).re ≤ ∑ k : Fin n,
      (B (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ))).re := by
  let e : Fin n → Source n := fun k => EuclideanSpace.single k 1
  have hsub (a b c : Source n) : B (a - b) c = B a c - B b c := by
    rw [hsym, map_sub, map_sub, ← hsym, ← hsym]
  have hsmul (a : ℂ) (b c : Source n) : B (a • b) c = conj a * B b c := by
    rw [hsym, map_smul, smul_eq_mul, map_mul, ← hsym]
  have hcoord (j : Fin n) :
      2 * (v j * B v (e j)).re - ‖v j‖ ^ 2 * (B v v).re ≤ (B (e j) (e j)).re := by
    have h := hp (e j - conj (v j) • v)
    rw [hsub, hsmul, conj_conj, map_sub, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, mul_conj', ← ofReal_pow,
      hsym (e j) v, ← map_mul] at h
    simp only [sub_re, conj_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    simp only [mul_re]
    linarith
  have hsum : v = ∑ k : Fin n, v k • e k := coordinate_decomposition v
  have hs : (∑ j : Fin n, v j * B v (e j)) = B v v := by
    conv_rhs => arg 2; rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hn : ∑ j : Fin n, ‖v j‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff] at hv
    simpa using hv.2
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← re_sum, hs, ← Finset.sum_mul] at h
  apply le_trans _ h
  linarith [mul_le_of_le_one_left (hp v) hn]

/-- For a contraction the exact unnormalized trace bounds every directional
error on the unit ball. -/
theorem abs_directional_le_trace [NeZero n] (hf : HasContractiveMetricAt f x)
    (v : Source n) (hv : ‖v‖ ≤ 1) :
    |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ (n : ℝ) * |projectiveDeficit f x| := by
  have hh := hf.hasHolomorphicLiftAt
  have hc (u : Source n) : projectiveDirectionalMetric f x u ≤ ‖u‖ ^ 2 := by
    obtain ⟨U, hU, hx, F, hF, h0, hrep, hcont⟩ := hf
    rw [projectiveDirectionalMetric_eq_of_lift hU hx hF h0 hrep]
    exact hcont u
  let B := fun u => -form f x u
  have hB (u : Source n) : (B u u).re = -(projectiveDirectionalMetric f x u - ‖u‖ ^ 2) := by
    simp only [B, ContinuousLinearMap.neg_apply, form_self hh, neg_re, ofReal_re]
  have hsym (u w : Source n) : B u w = conj (B w u) := by
    simp only [B, ContinuousLinearMap.neg_apply, map_neg, ← form_conj_symm hh u w]
  have hp (u : Source n) : 0 ≤ (B u u).re := by
    rw [hB]
    exact neg_nonneg.mpr (sub_nonpos.mpr (hc u))
  rw [abs_of_nonpos (sub_nonpos.mpr (hc v)), ← hB, abs_of_nonneg (projectiveDeficit_nonneg hf)]
  apply (diagonal_le_trace B hsym hp v hv).trans_eq
  rw [projectiveDeficit, ← traceDeficit_eq_mul_energyDeficit]
  unfold traceDeficit
  apply Finset.sum_congr rfl
  intro j _
  rw [hB, neg_sub, EuclideanSpace.norm_single, norm_one, one_pow]
  rfl

end
end SedenionicHopf.MetricDiscrepancy
