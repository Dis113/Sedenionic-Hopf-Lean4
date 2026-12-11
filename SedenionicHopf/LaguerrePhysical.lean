import SedenionicHopf.GaussianSchwartz
import SedenionicHopf.GaussianFourierTest

/-!
# Gaussian moments and differentiation of their Fourier integrals

Each derivative in the complex Gaussian parameter inserts one more
factor of minus the squared norm. A Gaussian with half the real part
of the parameter dominates the differentiated integrand locally.
-/

namespace SedenionicHopf.LaguerrePhysical

open MeasureTheory GaussianSchwartz GaussianFourierTest FourierPositive
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def moment (m : ℕ) (b : ℂ) (x : V) : ℂ := ((‖x‖ : ℂ)^2)^m * gaussian b x

private theorem real_weight (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ f : SchwartzMap V ℝ, ∀ x, f x = (‖x‖^2)^m * Real.exp (-b * ‖x‖^2) := by
  induction m with
  | zero =>
    exact ⟨realGaussianSchwartz b hb, fun x => by simp⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
      (hasTemperateGrowth_affine_norm_sq (V := V) 0 1) f, fun x => ?_⟩
    change f x * (0 + 1 * ‖x‖^2) = _
    rw [hf,pow_succ]
    ring

/-- Real positive parameters give actual Schwartz representatives at every order. -/
theorem schwartz (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ f : SchwartzMap V ℂ, ∀ x, f x = moment m (b:ℂ) x := by
  obtain ⟨f,hf⟩ := real_weight (V := V) m hb
  refine ⟨ofRealSchwartz f, fun x => ?_⟩
  rw [ofRealSchwartz_apply,hf,moment,gaussian_real,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_pow]

omit [InnerProductSpace ℝ V] in
theorem norm_moment (m : ℕ) (b : ℂ) (x : V) :
    ‖moment m b x‖ = (‖x‖^2)^m * Real.exp (-b.re * ‖x‖^2) := by
  rw [moment,norm_mul,norm_pow,norm_pow,Complex.norm_real,norm_norm,norm_gaussian]

omit [InnerProductSpace ℝ V] in
theorem continuous_moment (m : ℕ) (b : ℂ) : Continuous (moment (V := V) m b) :=
  (((Complex.continuous_ofReal.comp continuous_norm).pow 2).pow m).mul
    (continuous_gaussian b)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The absolute value depends on the real part of b alone. -/
theorem integrable (m : ℕ) {b : ℂ} (hb : 0 < b.re) :
    Integrable (moment (V := V) m b) := by
  obtain ⟨f,hf⟩ := schwartz (V := V) m hb
  refine f.integrable.norm.mono' (continuous_moment m b).aestronglyMeasurable ?_
  filter_upwards with x
  rw [hf,norm_moment,norm_moment,Complex.ofReal_re]

/-- Differentiate the literal Fourier integral with respect to the
Gaussian parameter on the open right half-plane. -/
theorem derivative (m : ℕ) {b : ℂ} (hb : 0 < b.re) (ξ : V) :
    HasDerivAt (fun z : ℂ => 𝓕 (moment m z : V → ℂ) ξ)
      (-𝓕 (moment (m+1) b : V → ℂ) ξ) b := by
  let F (k : ℕ) (z : ℂ) (x : V) := conj (phase x ξ) * moment k z x
  let F' (z : ℂ) (x : V) := -F (m+1) z x
  have hp : Continuous (fun x : V => phase x ξ) := by
    unfold phase
    exact continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hFc (k : ℕ) (z : ℂ) : Continuous (F k z) :=
    (continuous_star.comp hp).mul (continuous_moment k z)
  have hFnorm (k : ℕ) (z : ℂ) (x : V) : ‖F k z x‖ = ‖moment k z x‖ := by
    simp only [F,norm_mul,RCLike.norm_conj,norm_phase,one_mul]
  have hFint : Integrable (F m b) :=
    (integrable m hb).norm.mono' (hFc m b).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (hFnorm m b x).le))
  have hnear {z : ℂ} (hz : z ∈ Metric.ball b (b.re / 2)) : b.re / 2 ≤ z.re := by
    have hn : ‖z - b‖ < b.re / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hr : |z.re - b.re| < b.re / 2 :=
      (show |z.re - b.re| ≤ ‖z - b‖ from Complex.abs_re_le_norm (z - b)).trans_lt hn
    linarith [(abs_lt.mp hr).1]
  have hd (z : ℂ) (x : V) : HasDerivAt (fun z => F m z x) (F' z x) z := by
    convert ((((hasDerivAt_id z).neg.mul_const ((‖x‖ : ℂ)^2)).cexp.const_mul
      (((‖x‖ : ℂ)^2)^m)).const_mul (conj (phase x ξ))) using 1
    dsimp only [F',F,moment,gaussian,id_eq]
    rw [pow_succ]
    ring
  let b₀ : ℂ := (b.re/2 : ℝ)
  have hb₀ : 0 < b₀.re := half_pos hb
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F m) (F' := F') (bound := fun x : V => ‖moment (m+1) b₀ x‖) (half_pos hb)
    (Filter.Eventually.of_forall (fun z => (hFc m z).aestronglyMeasurable))
    hFint (hFc (m+1) b).neg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x z hz => by
      change ‖-F (m+1) z x‖ ≤ ‖moment (m+1) b₀ x‖
      rw [norm_neg,hFnorm,norm_moment,norm_moment]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hnear hz)) (sq_nonneg _))) (by positivity)))
    (integrable (m+1) hb₀).norm
    (Filter.Eventually.of_forall (fun x z _ => hd z x))
  convert hderiv using 1
  · funext z
    rw [← transform_volume, transform_eq]
  · rw [← transform_volume, transform_eq, ← integral_neg]

end
end SedenionicHopf.LaguerrePhysical
