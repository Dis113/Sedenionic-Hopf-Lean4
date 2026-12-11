import SedenionicHopf.RestrictPhysical

/-!
# Gaussian localization integrated on a frequency set

The spectral convolution is integrable jointly in both frequencies.
The center identity then gives joint integrability on the physical side
and allows the order of integration to be reversed for any band.
-/

namespace SedenionicHopf.RestrictEnergy

open MeasureTheory EuclideanWirtinger GaussianWindowNorms RestrictGaussian
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R : ℝ} {Φ : Source n → ℂ}

/-- Spectral energy of the localized function in a frequency band. -/
def energy (R : ℝ) (Φ : Source n → ℂ) (B : Set (Source n)) (y : Source n) : ℝ :=
  ∫ ξ in B, ‖𝓕 (localize R Φ y) ξ‖^2

/-- Amount of spectral window mass retained by a band. -/
def response (R : ℝ) (B : Set (Source n)) (η : Source n) : ℝ :=
  ∫ ξ in B, ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖^2

private def kernel (R : ℝ) (Φ : Source n → ℂ) (ξ η : Source n) : ℝ :=
  ‖𝓕 (fun x : Source n => (W R x : ℂ)) (ξ - η)‖^2 * ‖𝓕 Φ η‖^2

private theorem product (hr : 0 < R) (hs : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    Integrable (Function.uncurry (kernel R Φ)) (volume.prod volume) := by
  have hi := (GaussianWindowFourier.mass n hr).1.mul_prod hs
  exact ((measurePreserving_sub_prod volume volume).integrable_comp hi.aestronglyMeasurable).mpr hi

/-- The squared Fourier transform is integrable in frequency and center jointly. -/
theorem joint (hr : 0 < R) (hf : Integrable Φ) (hs : Integrable (fun η => ‖𝓕 Φ η‖^2)) :
    Integrable (fun p : Source n × Source n => ‖𝓕 (localize R Φ p.2) p.1‖^2)
      (volume.prod volume) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun ξ y => 𝓕 (localize R Φ y) ξ)
    (fun y => FourierPositive.continuous_transform (RestrictPhysical.integrable R hf y))
    (fun ξ => (regularity hr hf ξ).1.measurable)
  refine (integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall (fun ξ => (average hr hf ξ).1), ?_⟩
  refine (product hr hs).integral_prod_left.congr ?_
  filter_upwards with ξ
  simp only [Function.uncurry, Real.norm_of_nonneg (sq_nonneg _)]
  exact (average hr hf ξ).2.symm

/-- Fubini form of equation `capaverage33`, with integrability on both sides. -/
theorem band (hr : 0 < R) (hf : Integrable Φ) (hs : Integrable (fun η => ‖𝓕 Φ η‖^2))
    (B : Set (Source n)) :
    Integrable (energy R Φ B) ∧ Integrable (fun η => response R B η * ‖𝓕 Φ η‖^2) ∧
      (∫ y, energy R Φ B y) = ∫ η, response R B η * ‖𝓕 Φ η‖^2 := by
  have hi : Integrable (fun p : Source n × Source n => ‖𝓕 (localize R Φ p.2) p.1‖^2)
      ((volume.restrict B).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (joint hr hf hs).restrict
  have hk : Integrable (Function.uncurry (kernel R Φ)) ((volume.restrict B).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (product hr hs).restrict
  have he (η : Source n) : (∫ ξ in B, kernel R Φ ξ η) = response R B η * ‖𝓕 Φ η‖^2 := by
    unfold kernel response
    rw [integral_mul_const]
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · simp_rw [← he]
    exact hk.integral_prod_right
  · calc
      _ = ∫ ξ in B, ∫ y, ‖𝓕 (localize R Φ y) ξ‖^2 :=
        (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
      _ = ∫ ξ in B, ∫ η, kernel R Φ ξ η :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => (average hr hf ξ).2)
      _ = ∫ η, ∫ ξ in B, kernel R Φ ξ η := integral_integral_swap hk
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall he)

end
end SedenionicHopf.RestrictEnergy
