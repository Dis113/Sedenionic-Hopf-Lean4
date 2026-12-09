import SedenionicHopf.FourierPositive
import SedenionicHopf.FourierProjector
import SedenionicHopf.FourierScaling
import SedenionicHopf.ProjectiveProjector

/-!
# The continuum matrix inequality in the Fourier transfer argument

This module combines actual Fourier inversion and Fubini with the exact
scalar/traceless decomposition of a Hermitian trace-one matrix field.
Consequently, Fourier nonnegativity alone implies the lower bound on the
double integral used in Theorem 20.5 of the manuscript.

The separate holomorphic gauge, polarization, boundary-volume estimate,
and asymptotic energy-density argument are not assumed as axioms and are
not claimed as conclusions of this module.
-/

namespace SedenionicHopf.FourierTransfer

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {d : ℕ} [NeZero d]

/-- The kernel in the manuscript is bounded by the value at the origin,
as a consequence of actual Fourier positivity. -/
theorem kernel_bound {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (x y : V) :
    ‖(a (x - y)).re‖ ≤ (a 0).re := by
  simpa only [Real.norm_eq_abs] using
    (Complex.abs_re_le_norm _).trans (FourierPositive.norm_le_origin ha _)

theorem kernel_aestronglyMeasurable (a : SchwartzMap V ℂ) (μ : Measure V) :
    AEStronglyMeasurable (fun xy : V × V => (a (xy.1 - xy.2)).re) (μ.prod μ) :=
  (Complex.continuous_re.comp
    (a.continuous.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable

theorem kernel_integrable (a : SchwartzMap V ℂ)
    (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (fun xy : V × V => (a (xy.1 - xy.2)).re) (μ.prod μ) := by
  apply (integrable_const (SchwartzMap.seminorm ℂ 0 0 a)).mono'
    (kernel_aestronglyMeasurable a μ)
  filter_upwards with xy
  simpa only [Real.norm_eq_abs] using
    (Complex.abs_re_le_norm _).trans (a.norm_le_seminorm ℂ (xy.1 - xy.2))

/-- The exact identity behind the lower bound. Every non-scalar term is
the literal Fourier integral of the squared transform of a centered entry. -/
theorem integral_spectral_split {a : SchwartzMap V ℂ}
    (haReal : ∀ x, (a x).im = 0)
    (μ : Measure V) [IsFiniteMeasure μ] (P : V → FourierProjector.CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ) :
    (∫ xy : V × V, (a (xy.1 - xy.2)).re *
      (Matrix.trace (P xy.1 * P xy.2)).re ∂μ.prod μ) =
      (d : ℝ)⁻¹ * (∫ xy : V × V, (a (xy.1 - xy.2)).re ∂μ.prod μ) +
        ∑ i, ∑ j, ∫ ξ, (𝓕 a ξ).re *
          ‖FourierPositive.transform μ (fun x => FourierProjector.centered (P x) i j) ξ‖ ^ 2 := by
  have hCentered (i j : Fin d) :
      Integrable (fun x => FourierProjector.centered (P x) i j) μ :=
    FourierProjector.integrable_centered_entry μ P i j (hP i j)
  change (∫ xy, FourierProjector.traceIntegrand (fun x y => (a (x - y)).re) P xy
    ∂μ.prod μ) = _
  rw [FourierProjector.integral_trace_split μ (fun x y => (a (x - y)).re) P hHerm hTrace
    (kernel_integrable a μ) (fun i j =>
      FourierPositive.real_quadratic_integrable haReal (hCentered i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact FourierPositive.quadratic_eq_real haReal (hCentered i j)

/-- Absolute integrability of the actual matrix trace integrand on a
finite measure space, proved from integrable matrix entries. -/
theorem trace_integrable {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (μ : Measure V) [IsFiniteMeasure μ] (P : V → FourierProjector.CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ) :
    Integrable
      (fun xy : V × V => (a (xy.1 - xy.2)).re *
        (Matrix.trace (P xy.1 * P xy.2)).re) (μ.prod μ) := by
  apply FourierProjector.traceIntegrand_integrable μ
    (fun x y => (a (x - y)).re) P hHerm hTrace
  · exact (integrable_const ((a 0).re)).mono'
      (kernel_aestronglyMeasurable a μ)
      (Filter.Eventually.of_forall fun xy => kernel_bound ha xy.1 xy.2)
  · intro i j
    exact FourierProjector.entryIntegrand_integrable_of_bounded_kernel μ
      (fun x y => (a (x - y)).re) P i j
      (FourierProjector.integrable_centered_entry μ P i j (hP i j))
      (kernel_aestronglyMeasurable a μ)
      (Filter.Eventually.of_forall fun xy => kernel_bound ha xy.1 xy.2)

/-- The scalar part survives: the actual Fourier condition implies the
continuum lower bound, without assuming positivity of a matrix kernel. -/
theorem scalar_lower_bound {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0)
    (μ : Measure V) [IsFiniteMeasure μ] (P : V → FourierProjector.CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ) :
    (d : ℝ)⁻¹ * (∫ xy : V × V, (a (xy.1 - xy.2)).re ∂μ.prod μ) ≤
      ∫ xy : V × V, (a (xy.1 - xy.2)).re *
        (Matrix.trace (P xy.1 * P xy.2)).re ∂μ.prod μ := by
  apply FourierProjector.scalar_le_integral_trace_of_bounded_kernel μ
    (fun x y => (a (x - y)).re) P hHerm hTrace hP
    (kernel_aestronglyMeasurable a μ)
    (Filter.Eventually.of_forall fun xy => kernel_bound ha xy.1 xy.2)
  intro i j
  exact FourierPositive.quadratic_nonneg_real ha haReal
    (FourierProjector.integrable_centered_entry μ P i j (hP i j))

/-- The same lower bound divided by the total mass, as in the averaged
integral in the manuscript. -/
theorem normalized_scalar_lower_bound {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0)
    (μ : Measure V) [IsFiniteMeasure μ] (P : V → FourierProjector.CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ) :
    ((d : ℝ)⁻¹ * (∫ xy : V × V, (a (xy.1 - xy.2)).re ∂μ.prod μ)) /
        μ.real Set.univ ≤
      (∫ xy : V × V, (a (xy.1 - xy.2)).re *
        (Matrix.trace (P xy.1 * P xy.2)).re ∂μ.prod μ) / μ.real Set.univ := by
  exact div_le_div_of_nonneg_right (scalar_lower_bound ha haReal μ P hHerm hTrace hP)
    ENNReal.toReal_nonneg

/-- A signed test only needs an overlap estimate where it is positive.
Its nonpositive part contributes an upper bound of zero. -/
theorem signed_kernel_mul_le {k t g C : ℝ} (hC : 0 ≤ C) (hk : k ≤ C)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hOverlap : 0 < k → t ≤ g) :
    k * t ≤ C * g := by
  by_cases hk' : 0 < k
  · exact mul_le_mul hk (hOverlap hk') ht hC
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hk') ht).trans
      (mul_nonneg hC hg)

/-- Integrating an actual pointwise overlap estimate gives the upper
comparison used alongside the Fourier lower bound. -/
theorem trace_integral_upper_bound {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (μ : Measure V) [IsFiniteMeasure μ] (P : V → FourierProjector.CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ)
    (g : V × V → ℝ) (hg : Integrable g (μ.prod μ))
    (hgNonneg : ∀ᵐ xy ∂μ.prod μ, 0 ≤ g xy)
    (htNonneg : ∀ᵐ xy ∂μ.prod μ, 0 ≤ (Matrix.trace (P xy.1 * P xy.2)).re)
    (hOverlap : ∀ᵐ xy ∂μ.prod μ, 0 < (a (xy.1 - xy.2)).re →
      (Matrix.trace (P xy.1 * P xy.2)).re ≤ g xy) :
    (∫ xy : V × V, (a (xy.1 - xy.2)).re *
      (Matrix.trace (P xy.1 * P xy.2)).re ∂μ.prod μ) ≤
        (a 0).re * ∫ xy, g xy ∂μ.prod μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (trace_integrable ha μ P hHerm hTrace hP) (hg.const_mul _)
  filter_upwards [hgNonneg, htNonneg, hOverlap] with xy hgn htn ho
  have hk : (a (xy.1 - xy.2)).re ≤ (a 0).re :=
    (le_abs_self _).trans (FourierPositive.abs_re_le_origin ha _)
  exact signed_kernel_mul_le (FourierPositive.origin_nonneg ha) hk htn hgn ho

/-- The scaled inequality for actual homogeneous coordinates. Neither a
projector axiom nor positivity of an abstract kernel is an input. -/
theorem projective_overlap_lower_bound {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0) (R : ℝ) (hR : 0 < R)
    (μ : Measure V) [IsFiniteMeasure μ]
    (G : V → ProjectiveProjector.CVec d) (hG : Measurable G)
    (hGNonzero : ∀ᵐ x ∂μ, G x ≠ 0) :
    (d : ℝ)⁻¹ * (∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re ∂μ.prod μ) ≤
      ∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re *
        (Complex.normSq (ProjectiveProjector.hermitianProduct (G xy.1) (G xy.2)) /
          (ProjectiveProjector.normSq (G xy.1) * ProjectiveProjector.normSq (G xy.2)))
        ∂μ.prod μ := by
  have hHerm : ∀ᵐ x ∂μ, (ProjectiveProjector.projector (G x)).IsHermitian :=
    Filter.Eventually.of_forall fun x => ProjectiveProjector.isHermitian_projector (G x)
  have hTrace : ∀ᵐ x ∂μ, Matrix.trace (ProjectiveProjector.projector (G x)) = 1 :=
    hGNonzero.mono fun x hx => ProjectiveProjector.trace_projector (G x) hx
  have h := scalar_lower_bound (FourierScaling.dilate_hasNonnegativeFourier ha R hR)
    (FourierScaling.dilate_real haReal R hR) μ (fun x => ProjectiveProjector.projector (G x))
    hHerm hTrace (ProjectiveProjector.integrable_projector_apply μ hG)
  simpa only [FourierScaling.dilate_apply, ProjectiveProjector.re_trace_projector_mul] using h

/-- The combined lower and upper comparison, for a signed Fourier test
and actual projectors. An overlap bound is only required up to radius `R`.
Deriving that overlap bound from a projective metric is the separate
holomorphic content of Lemmas 20.3 and 20.4. -/
theorem projective_overlap_comparison {a : SchwartzMap V ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a)
    (haReal : ∀ x, (a x).im = 0)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (R : ℝ) (hR : 0 < R)
    (μ : Measure V) [IsFiniteMeasure μ]
    (G : V → ProjectiveProjector.CVec d) (hG : Measurable G)
    (hGNonzero : ∀ᵐ x ∂μ, G x ≠ 0)
    (g : V × V → ℝ) (hg : Integrable g (μ.prod μ))
    (hgNonneg : ∀ᵐ xy ∂μ.prod μ, 0 ≤ g xy)
    (hOverlap : ∀ᵐ xy ∂μ.prod μ, ‖xy.1 - xy.2‖ ≤ R →
      (Matrix.trace (ProjectiveProjector.projector (G xy.1) *
        ProjectiveProjector.projector (G xy.2))).re ≤ g xy) :
    (d : ℝ)⁻¹ * (∫ xy : V × V, (a (R⁻¹ • (xy.1 - xy.2))).re ∂μ.prod μ) ≤
      (a 0).re * ∫ xy, g xy ∂μ.prod μ := by
  let P : V → FourierProjector.CMat d := fun x => ProjectiveProjector.projector (G x)
  have hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian :=
    Filter.Eventually.of_forall fun x => ProjectiveProjector.isHermitian_projector (G x)
  have hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1 :=
    hGNonzero.mono fun x hx => ProjectiveProjector.trace_projector (G x) hx
  have hP : ∀ i j, Integrable (fun x => P x i j) μ :=
    ProjectiveProjector.integrable_projector_apply μ hG
  have hPositive := FourierScaling.dilate_hasNonnegativeFourier ha R hR
  have hLow := scalar_lower_bound hPositive (FourierScaling.dilate_real haReal R hR)
    μ P hHerm hTrace hP
  have hUp := trace_integral_upper_bound hPositive μ P hHerm hTrace hP g hg hgNonneg
    (Filter.Eventually.of_forall fun xy => ProjectiveProjector.overlap_nonneg (G xy.1) (G xy.2))
    (hOverlap.mono fun xy ho hpos => ho (by
      by_contra hn
      have hneg := FourierScaling.dilate_nonpos_outside haSign R hR
        (xy.1 - xy.2) (le_of_lt (lt_of_not_ge hn))
      exact (not_lt_of_ge hneg) hpos))
  simpa only [FourierScaling.dilate_apply, smul_zero] using hLow.trans hUp

end
end SedenionicHopf.FourierTransfer
