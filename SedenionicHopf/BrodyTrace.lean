import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The trace contribution to the Fourier bound (Theorem 20.5)

A nonnegative quadratic form on real scalar test functions bounds from below
the sum of its values on the real and imaginary entries of a trace-one
matrix field. This is the algebraic step after applying Fourier positivity in
the manuscript. The test-function space can be infinite-dimensional; the
finite sums below run only over matrix indices.
-/

namespace SedenionicHopf.Brody

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The variance identity for a bilinear form, with an arbitrary finite family
whose mean is `m`. It does not require symmetry. -/
theorem bilinear_centered_sum {d : ℕ} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (f : Fin d → E) (m : E) (hm : ∑ i, f i = (d : ℝ) • m) :
    ∑ i, B (f i - m) (f i - m) = (∑ i, B (f i) (f i)) - d * B m m := by
  have hleft : (∑ i, B (f i) m) = d * B m m := by
    calc
      _ = B (∑ i, f i) m := by simp
      _ = _ := by rw [hm]; simp
  have hright : (∑ i, B m (f i)) = d * B m m := by
    rw [← map_sum, hm]
    simp
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  rw [hleft, hright]
  simp

/-- The scalar trace term surviving a positive Fourier test. In the application
`u` is the indicator of the observation window, and `re` and `im` are the
windowed real and imaginary parts of the entries of a Hermitian projector.
The quadratic form is supplied by the Fourier test. The inequality holds for
all such forms and for all trace-normalized arrays. -/
theorem trace_energy_lower_bound {d : ℕ} (hd : 0 < d)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (re im : Fin d → Fin d → E) (u : E) (hu : ∑ i, re i i = u) :
    B u u / d ≤ ∑ i, ∑ j, (B (re i j) (re i j) + B (im i j) (im i j)) := by
  classical
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let m := (d : ℝ)⁻¹ • u
  have hm : (∑ i, re i i) = (d : ℝ) • m := by
    rw [hu]
    simp [m, smul_smul, hd']
  have hvar := bilinear_centered_sum B (fun i => re i i) m hm
  have hnonneg : 0 ≤ ∑ i, B (re i i - m) (re i i - m) :=
    Finset.sum_nonneg (fun i _ => hB _)
  have hmean : (d : ℝ) * B m m = B u u / d := by
    simp [m, smul_eq_mul, div_eq_mul_inv]
    field_simp
    ring
  rw [hvar, hmean] at hnonneg
  apply le_trans (sub_nonneg.mp hnonneg)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (le_add_of_nonneg_right (hB (im i i)))
  exact Finset.single_le_sum
    (f := fun j => B (re i j) (re i j) + B (im i j) (im i j))
    (fun j _ => add_nonneg (hB _) (hB _)) (Finset.mem_univ i)


section Window

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem window_integrable (f : X × X → ℝ) (hf : Continuous f) :
    Integrable f (μ.prod μ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The bilinear form of a continuous kernel integrated over a compact window. -/
noncomputable def windowForm (K : C(X × X, ℝ)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∫ z, K z * f z.1 * g z.2 ∂μ.prod μ)
    (by
      intro f g h
      simp only [ContinuousMap.add_apply, mul_add, add_mul]
      apply integral_add <;> apply window_integrable <;> fun_prop)
    (by
      intro r f g
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring)
    (by
      intro f g h
      simp only [ContinuousMap.add_apply, mul_add]
      apply integral_add <;> apply window_integrable <;> fun_prop)
    (by
      intro r f g
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring)

/-- A single cosine-difference Fourier mode is a positive kernel on any
compact measured window. The double integral is the sum of two real squares. -/
theorem cosine_mode_nonneg (θ f : C(X, ℝ)) :
    0 ≤ ∫ z : X × X, Real.cos (θ z.1 - θ z.2) * f z.1 * f z.2 ∂μ.prod μ := by
  let c := fun x => Real.cos (θ x) * f x
  let s := fun x => Real.sin (θ x) * f x
  have he (z : X × X) : Real.cos (θ z.1 - θ z.2) * f z.1 * f z.2 =
      c z.1 * c z.2 + s z.1 * s z.2 := by
    dsimp [c, s]
    rw [Real.cos_sub]
    ring
  simp_rw [he]
  rw [integral_add, integral_prod_mul, integral_prod_mul]
  · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · apply window_integrable
    dsimp [c]
    fun_prop
  · apply window_integrable
    dsimp [s]
    fun_prop

/-- The positivity needed by the projector test follows from a real inverse
Fourier representation by a positive spectral measure. The joint-integrability
hypothesis is precisely the hypothesis used to interchange the integrals. -/
theorem windowForm_nonneg_of_cosine_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (θ : Ω → C(X, ℝ)) (K : C(X × X, ℝ))
    (hK : ∀ z : X × X, K z = ∫ w, Real.cos (θ w z.1 - θ w z.2) ∂ν)
    (f : C(X, ℝ))
    (hint : Integrable (fun t : (X × X) × Ω =>
      Real.cos (θ t.2 t.1.1 - θ t.2 t.1.2) * f t.1.1 * f t.1.2)
      ((μ.prod μ).prod ν)) :
    0 ≤ windowForm μ K f f := by
  change 0 ≤ ∫ z : X × X, K z * f z.1 * f z.2 ∂μ.prod μ
  simp_rw [hK, ← integral_mul_const]
  rw [integral_integral_swap hint]
  exact integral_nonneg (fun w => cosine_mode_nonneg μ (θ w) f)

/-- Integrated form of the trace lower bound in the proof of Theorem 20.5.
Both sides use the unnormalized product measure, so the common factor
given by the reciprocal of the window volume cancels. -/
theorem window_trace_lower_bound {d : ℕ} (hd : 0 < d) (K : C(X × X, ℝ))
    (hK : ∀ f : C(X, ℝ), 0 ≤ windowForm μ K f f)
    (re im : Fin d → Fin d → C(X, ℝ))
    (htrace : ∑ i, re i i = 1) :
    (∫ z : X × X, K z ∂μ.prod μ) / d ≤
      ∫ z : X × X, K z * ∑ i, ∑ j,
        (re i j z.1 * re i j z.2 + im i j z.1 * im i j z.2) ∂μ.prod μ := by
  have lower := trace_energy_lower_bound hd (windowForm μ K) hK re im 1 htrace
  change (∫ z : X × X, K z * (1 : ℝ) * 1 ∂μ.prod μ) / d ≤
    ∑ i, ∑ j, ((∫ z : X × X, K z * re i j z.1 * re i j z.2 ∂μ.prod μ) +
      ∫ z : X × X, K z * im i j z.1 * im i j z.2 ∂μ.prod μ) at lower
  simpa only [mul_one] using lower.trans_eq (by
    simp_rw [Finset.mul_sum, mul_add, ← mul_assoc]
    simp (disch := (intros; apply window_integrable; fun_prop)) only
      [integral_finset_sum, integral_add])

/-- The continuous trace obstruction of §20.3 for any kernel represented by a
finite positive spectral measure. Only measurability of the family of
continuous phases is needed; joint integrability is derived from compactness.
In the planar Fourier application the phase is `2π⟪w, x⟫`. -/
theorem spectral_trace_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (θ : Ω → C(X, ℝ)) (K : C(X × X, ℝ))
    (hθ : Measurable (fun t : X × Ω => θ t.2 t.1))
    (hK : ∀ z : X × X, K z = ∫ w, Real.cos (θ w z.1 - θ w z.2) ∂ν)
    {d : ℕ} (hd : 0 < d) (re im : Fin d → Fin d → C(X, ℝ))
    (htrace : ∑ i, re i i = 1) :
    (∫ z : X × X, K z ∂μ.prod μ) / d ≤
      ∫ z : X × X, K z * ∑ i, ∑ j,
        (re i j z.1 * re i j z.2 + im i j z.1 * im i j z.2) ∂μ.prod μ := by
  apply window_trace_lower_bound μ hd K _ re im htrace
  intro f
  apply windowForm_nonneg_of_cosine_integral μ ν θ K hK f
  apply (integrable_const (‖f‖ * ‖f‖)).mono'
  · have h₁ : Measurable (fun t : (X × X) × Ω => θ t.2 t.1.1) :=
      hθ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h₂ : Measurable (fun t : (X × X) × Ω => θ t.2 t.1.2) :=
      hθ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (((Real.continuous_cos.measurable.comp (h₁.sub h₂)).mul
      (f.continuous.measurable.comp (measurable_fst.comp measurable_fst))).mul
      (f.continuous.measurable.comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable
  · filter_upwards with t
    simp only [norm_mul]
    calc
      _ ≤ 1 * ‖f‖ * ‖f‖ := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact f.norm_coe_le_norm _
        · exact f.norm_coe_le_norm _
      _ = _ := by ring

end Window

end SedenionicHopf.Brody
