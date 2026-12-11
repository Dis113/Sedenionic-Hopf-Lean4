import SedenionicHopf.MeanMultiplier
import SedenionicHopf.WindowTail

/-!
# Returning to the Bargmann trace in equation smoothL133

The linearization error costs one additional power of Q after multiplying
by R². All constants below are independent of the depth of iteration.
-/

namespace SedenionicHopf.MeanRemainder

open Filter MeasureTheory EuclideanWirtinger GaussianWindowNorms GaussianCutoff
  ControlledHolomorphicGauge BargmannInput BargmannLinearization Chapter20Localization
  MeanNorm MeanMultiplier MeanSymbol WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {B Q R S ε K H X : ℝ} {G : Source n → Source d}

def spectrum (T S R : ℝ) (G : Source n → Source d) (ξ : Source n) : ℂ :=
  (↑(R ^ 2) : ℂ) * (band (R⁻¹ • ξ) *
    (𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ -
      𝓕 (fun x : Source n => (W S x : ℂ)) ξ))

open private WindowTail.split from SedenionicHopf.WindowTail

theorem replace {j : ℕ} (hQ : 0 < Q) (hS : 0 < S) (hk : Kernels n K R)
    (hK : 0 ≤ K) (hr : R ^ 2 ≤ H * Q) (hg : Good (Q ^ 2) ε G) (hε : ε ≤ 1)
    (hl : Linearized Q S B (j + 1) G)
    (hu : Bound (localized R (hat (fun x => W S x * theta (Q ^ 2) x)
      (potentialError G))) X) :
    Bound (spectrum (Q ^ 2) S R G) (X + H * K * ((Q⁻¹) ^ j * Real.exp (-B * Q))) := by
  let e := fun x => (remainder (Q ^ 2) S G x : ℂ)
  have he : Bound (𝓕 e) ((Q⁻¹) ^ (j+1) * Real.exp (-B * Q)) := by
    refine ⟨e,hl.2.1.ofReal,rfl,?_⟩
    simp only [e, Complex.norm_real, Real.norm_eq_abs, inv_pow]
    exact (le_inv_mul_iff₀ (by positivity)).mpr hl.2.2.2.1
  have heq : spectrum (Q ^ 2) S R G = fun ξ =>
      localized R (hat (fun x => W S x * theta (Q ^ 2) x) (potentialError G)) ξ +
      localized R (𝓕 e) ξ := by
    funext ξ
    have h := (WindowTail.split hS hg hε hl).2 ξ
    unfold spectrum localized
    rw [← mul_add, ← mul_add]
    congr 2
    unfold hat e
    exact sub_eq_iff_eq_add.mpr (by rw [sub_eq_iff_eq_add.mp h]; ring)
  rw [heq]
  refine MeanAlgebra.weaken (MeanAlgebra.add hu (localize hk he)) (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right hr (by positivity :
    0 ≤ K * ((Q⁻¹) ^ (j+1) * Real.exp (-B * Q)))).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

/-- Absorb the terminal potential and the Gaussian volume. -/
theorem terminal {κ C E : ℝ} {p j : ℕ}
    (hQ : 0 < Q) (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hr : R ^ 2 ≤ H * Q) :
    (Q⁻¹) ^ (1 + p + 3 * n + j) *
        (R ^ 2 * (K * (C * Q ^ p * E * (width κ Q ^ 2) ^ n))) ≤
      H * K * C * (κ ^ 2) ^ n * ((Q⁻¹) ^ j * E) := by
  rw [width_sq _ hQ.le]
  calc
    _ ≤ (Q⁻¹) ^ (1 + p + 3 * n + j) *
        (H * Q * (K * (C * Q ^ p * E * (κ ^ 2 * Q ^ 3) ^ n))) := by gcongr
    _ = _ := by
      rw [pow_add, pow_add, pow_add, pow_one, inv_pow Q p, inv_pow Q (3*n),
        mul_pow, ← pow_mul]
      field_simp
      ring

end
end SedenionicHopf.MeanRemainder
