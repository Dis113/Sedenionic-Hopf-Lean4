import SedenionicHopf.FourierPositive

/-!
# Fourier transformation under a parameter integral

The only analytic hypothesis is absolute integrability on the product of
Euclidean space and the parameter measure. The parameter space needs no
topology. All Fourier transforms are the literal Mathlib Fourier integrals.

The spectral integrability conclusions below concern the parameter variable
at each fixed frequency. They do not assert integrability in frequency.
-/

namespace SedenionicHopf.FourierParameterIntegral

open MeasureTheory
open scoped FourierTransform ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

omit [SigmaFinite μ] in
private theorem integrable_phase_product {q : V × α → ℂ}
    (hq : Integrable q (volume.prod μ)) (ξ : V) :
    Integrable (fun p : V × α => conj (FourierPositive.phase p.1 ξ) * q p)
      (volume.prod μ) := by
  have hp₀ : Continuous (fun x : V => FourierPositive.phase x ξ) := by
    unfold FourierPositive.phase
    exact continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hp : Continuous (fun x : V => conj (FourierPositive.phase x ξ)) :=
    continuous_star.comp hp₀
  apply hq.bdd_mul
    (hp.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable
  exact ⟨1, fun p => by simp⟩

private theorem integral_phase_mul_const (f : V → ℂ) (c : ℂ) (ξ : V) :
    (∫ x, conj (FourierPositive.phase x ξ) * (f x * c)) = 𝓕 f ξ * c := by
  simp_rw [← mul_assoc]
  rw [integral_mul_const, ← FourierPositive.transform_eq, FourierPositive.transform_volume]

/-- Integrating out the parameter produces an `L¹` spatial function. -/
theorem integrable_integral_mul {k : α → V → ℂ} {g : α → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1 * g p.2) (volume.prod μ)) :
    Integrable (fun x => ∫ u, k u x * g u ∂μ) :=
  h.integral_prod_left

/-- At each fixed frequency, the transformed weighted kernels are integrable in the parameter. -/
theorem integrable_fourier_parameter_mul {k : α → V → ℂ} {g : α → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1 * g p.2) (volume.prod μ)) (ξ : V) :
    Integrable (fun u => 𝓕 (k u) ξ * g u) μ := by
  have hi := (integrable_phase_product h ξ).integral_prod_right
  simpa only [integral_phase_mul_const] using hi

/-- Fourier transformation commutes with an absolutely integrable weighted parameter integral. -/
theorem fourier_integral_mul {k : α → V → ℂ} {g : α → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1 * g p.2) (volume.prod μ)) (ξ : V) :
    𝓕 (fun x => ∫ u, k u x * g u ∂μ) ξ = ∫ u, 𝓕 (k u) ξ * g u ∂μ := by
  calc
    𝓕 (fun x => ∫ u, k u x * g u ∂μ) ξ =
        ∫ x, ∫ u, conj (FourierPositive.phase x ξ) * (k u x * g u) ∂μ := by
      rw [← FourierPositive.transform_volume, FourierPositive.transform_eq]
      apply integral_congr_ae
      filter_upwards with x
      exact (integral_const_mul _ _).symm
    _ = ∫ u, (∫ x, conj (FourierPositive.phase x ξ) * (k u x * g u)) ∂μ :=
      integral_integral_swap (integrable_phase_product h ξ)
    _ = ∫ u, 𝓕 (k u) ξ * g u ∂μ := by
      simp only [integral_phase_mul_const]

/-- The spatial integrability conclusion without a separate parameter weight. -/
theorem integrable_integral {k : α → V → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1) (volume.prod μ)) :
    Integrable (fun x => ∫ u, k u x ∂μ) :=
  h.integral_prod_left

/-- The parameter integrability conclusion without a separate weight. -/
theorem integrable_fourier_parameter {k : α → V → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1) (volume.prod μ)) (ξ : V) :
    Integrable (fun u => 𝓕 (k u) ξ) μ := by
  simpa only [mul_one] using
    integrable_fourier_parameter_mul (k := k) (g := fun _ => 1)
      (by simpa only [mul_one] using h) ξ

/-- The unweighted Fourier/Fubini interchange. -/
theorem fourier_integral {k : α → V → ℂ}
    (h : Integrable (fun p : V × α => k p.2 p.1) (volume.prod μ)) (ξ : V) :
    𝓕 (fun x => ∫ u, k u x ∂μ) ξ = ∫ u, 𝓕 (k u) ξ ∂μ := by
  simpa only [mul_one] using fourier_integral_mul (k := k) (g := fun _ => 1)
    (by simpa only [mul_one] using h) ξ

end SedenionicHopf.FourierParameterIntegral
