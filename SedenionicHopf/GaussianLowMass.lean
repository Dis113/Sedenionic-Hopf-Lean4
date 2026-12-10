import SedenionicHopf.GaussianWindowFourierTilt

/-!
# The low frequency part of the shell estimate

The squared L² error costs at most the maximum exponential weight on the
low frequency set. A free positive parameter controls the loss in front of
the Gaussian main term. All integrals in the comparison are integrable.
-/

namespace SedenionicHopf.GaussianLowMass

open MeasureTheory Filter EuclideanWirtinger GaussianWindowNorms
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem weighted_triangle (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z‖ ^ 2 ≤ (1 + η) * ‖w‖ ^ 2 + (1 + η⁻¹) * ‖z - w‖ ^ 2 := by
  have h : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa using norm_add_le w (z - w)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  apply (mul_le_mul_left hη).mp
  rw [mul_add η ((1 + η) * _), ← mul_assoc η (1 + η⁻¹), mul_add η 1 η⁻¹,
    mul_inv_cancel₀ hη.ne']
  nlinarith [sq_nonneg (η * ‖w‖ - ‖z - w‖)]

/-- Integrability and a normalized bound on the region `s ≤ R²/2`. -/
theorem integrableOn_and_bound (n : ℕ) {S R δ η : ℝ}
    (hS : 0 < S) (_hδ : 0 ≤ δ) (hη : 0 < η) {b : Source n → ℂ} (hb : Continuous b)
    (hi : Integrable (fun ξ => ‖b ξ - 𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2))
    (he : (∫ ξ, ‖b ξ - 𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ≤ δ ^ 2) :
    let lam := 1 + (S ^ 2)⁻¹
    let U := {ξ : Source n | ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2 / 2}
    let V := (S ^ 2 / 2) ^ n
    IntegrableOn (fun ξ => Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) U ∧
      V⁻¹ * (∫ ξ in U, Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) ≤
        (1 + η) * (1 + ((2 ^ n - 1) / 2) / S ^ 2) +
          (1 + η⁻¹) * Real.exp (π * lam * R ^ 2 / 2) * V⁻¹ * δ ^ 2 := by
  intro lam U V
  let f := 𝓕 (fun x : Source n => (W S x : ℂ))
  let A := fun ξ : Source n => Real.exp (π * ‖ξ‖ ^ 2 / lam)
  let B := Real.exp (π * lam * R ^ 2 / 2)
  let F := fun ξ => A ξ * ‖f ξ‖ ^ 2
  let E := fun ξ => ‖b ξ - f ξ‖ ^ 2
  let H := fun ξ => (1 + η) * F ξ + (1 + η⁻¹) * B * E ξ
  have hlam : 0 < lam := by unfold lam; positivity
  have hV : 0 < V := by unfold V; positivity
  have hm : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  have hF : Integrable F := (GaussianWindowFourierTilt.integral_eq n hS).1
  have hE : Integrable E := hi
  have hH : Integrable H := (hF.const_mul _).add (hE.const_mul _)
  have hcomp : ∀ᵐ ξ ∂volume.restrict U, A ξ * ‖b ξ‖ ^ 2 ≤ H ξ := by
    filter_upwards [ae_restrict_mem hm] with ξ hξ
    have hξ' : ‖ξ‖ ^ 2 ≤ R ^ 2 / 2 * lam ^ 2 := (div_le_iff₀ (by positivity)).mp hξ
    have hA : A ξ ≤ B := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hlam]
      exact (mul_le_mul_of_nonneg_left hξ' Real.pi_pos.le).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (weighted_triangle (b ξ) (f ξ) hη)
      (Real.exp_pos _).le).trans ?_
    calc
      _ = (1 + η) * F ξ + (1 + η⁻¹) * A ξ * E ξ := by unfold F E A; ring
      _ ≤ H ξ := by unfold H E; gcongr
  have hu : IntegrableOn (fun ξ => Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) U := by
    refine hH.restrict.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hcomp] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact hξ
  refine ⟨hu, ?_⟩
  have h1 : (∫ ξ in U, A ξ * ‖b ξ‖ ^ 2) ≤ ∫ ξ, H ξ :=
    (integral_mono_ae hu hH.restrict hcomp).trans
      (setIntegral_le_integral hH (Eventually.of_forall fun ξ => by
        unfold H F E A B; positivity))
  have h2 : V⁻¹ * (∫ ξ, F ξ) ≤ 1 + ((2 ^ n - 1) / 2) / S ^ 2 :=
    (GaussianWindowFourierTilt.bounds n hS).2
  have h3 : (∫ ξ, E ξ) ≤ δ ^ 2 := he
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ V⁻¹)).trans ?_
  unfold H
  rw [integral_add (hF.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul,
    mul_add, mul_left_comm V⁻¹ (1 + η), ← mul_assoc V⁻¹ _ (∫ ξ, E ξ), mul_comm V⁻¹ ((1 + η⁻¹) * B)]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul_of_nonneg_left h3 (by unfold B; positivity : 0 ≤ (1 + η⁻¹) * B * V⁻¹))

/-- The low frequency estimate with an arbitrary positive loss parameter. -/
theorem bound (n : ℕ) {S R δ η : ℝ}
    (hS : 0 < S) (hδ : 0 ≤ δ) (hη : 0 < η) {b : Source n → ℂ} (hb : Continuous b)
    (hi : Integrable (fun ξ => ‖b ξ - 𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2))
    (he : (∫ ξ, ‖b ξ - 𝓕 (fun x : Source n => (W S x : ℂ)) ξ‖ ^ 2) ≤ δ ^ 2) :
    let lam := 1 + (S ^ 2)⁻¹
    let U := {ξ : Source n | ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2 / 2}
    let V := (S ^ 2 / 2) ^ n
    V⁻¹ * (∫ ξ in U, Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) ≤
        (1 + η) * (1 + ((2 ^ n - 1) / 2) / S ^ 2) +
          (1 + η⁻¹) * Real.exp (π * lam * R ^ 2 / 2) * V⁻¹ * δ ^ 2 := by

  exact (integrableOn_and_bound n (R := R) hS hδ hη hb hi he).2

end

end SedenionicHopf.GaussianLowMass
