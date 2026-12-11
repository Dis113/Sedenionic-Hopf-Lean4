import SedenionicHopf.MeanRemainder
import SedenionicHopf.MomentIteration

/-!
# Interpolating the linearization remainder at its exponential scale
-/

namespace SedenionicHopf.MomentRemainder

open Filter MeasureTheory EuclideanWirtinger GaussianWindowNorms GaussianCutoff
  ControlledHolomorphicGauge BargmannInput BargmannLinearization Chapter20Localization
  MomentAlgebra MeanMultiplier MeanSymbol WindowDecay MeanRemainder
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {B Q R S ε K H X p : ℝ} {G : Source n → Source d}

/-- Split the normalized error at one. The same argument covers p = 1 and p = 2. -/
theorem between (hp : 1 ≤ p) (hp' : p ≤ 2) {e : Source n → ℝ} {z : ℝ} (hz : 0 < z)
    (hi : Integrable e) (hi' : Integrable (fun x => e x ^ 2))
    (h1 : (∫ x, |e x|) ≤ z) (h2 : Real.sqrt (∫ x, e x ^ 2) ≤ z) :
    eLpNorm (fun x => (e x : ℂ)) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (2 * z) := by
  have h := zero_lt_one.trans_le hp
  let w := fun x => |e x| / z + e x ^ 2 / z ^ 2
  have hw : Integrable w := (hi.abs.div_const z).add (hi'.div_const _)
  have hn (x) : 0 ≤ w x := by unfold w; positivity
  have hb : (∫ x, w x) ≤ 2 := by
    have hs := (Real.sqrt_le_iff.mp h2).2
    unfold w
    rw [integral_add (hi.abs.div_const z) (hi'.div_const _), integral_div, integral_div]
    exact (add_le_add ((div_le_one hz).mpr h1)
      ((div_le_one (sq_pos_of_pos hz)).mpr hs)).trans_eq (by norm_num)
  refine (MomentPhysical.weighted h hw hn hz.le ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    have he : |e x| = z * (|e x| / z) := by field_simp
    conv_lhs => rw [he,Real.mul_rpow hz.le (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold w
    rcases le_total (|e x| / z) 1 with hl | hl
    · exact (Real.rpow_le_self_of_le_one (by positivity) hl hp).trans
        (le_add_of_nonneg_right (by positivity))
    · refine (Real.rpow_le_rpow_of_exponent_le hl hp').trans ?_
      rw [Real.rpow_two,div_pow,sq_abs]
      exact le_add_of_nonneg_left (by positivity)
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (integral_nonneg hn) hb
      (by positivity : 0 ≤ p⁻¹)).trans (Real.rpow_le_self_of_one_le (by norm_num)
        (inv_le_one_of_one_le₀ hp))) hz.le

open private WindowTail.split from SedenionicHopf.WindowTail

theorem replace (hp : 1 ≤ p) (hp' : p ≤ 2) {j : ℕ} (hQ : 0 < Q) (hS : 0 < S) (hk : Kernels n K R)
    (hK : 0 ≤ K) (hr : R ^ 2 ≤ H * Q) (hg : Good (Q ^ 2) ε G) (hε : ε ≤ 1)
    (hl : Linearized Q S B (j + 1) G)
    (hu : Bound p (localized R (hat (fun x => W S x * theta (Q ^ 2) x)
      (potentialError G))) X) :
    Bound p (MeanRemainder.spectrum (Q ^ 2) S R G) (X + H * K * 2 * ((Q⁻¹) ^ j * Real.exp (-B * Q))) := by
  let e := fun x => (remainder (Q ^ 2) S G x : ℂ)
  have he : Bound p (𝓕 e) (2 * ((Q⁻¹) ^ (j+1) * Real.exp (-B * Q))) := by
    refine ⟨e,hl.2.1.ofReal,rfl,?_,by positivity⟩
    rw [inv_pow]
    exact between hp hp' (by positivity) hl.2.1 hl.2.2.1
      ((le_inv_mul_iff₀ (by positivity)).mpr hl.2.2.2.1)
      ((le_inv_mul_iff₀ (by positivity)).mpr hl.2.2.2.2)
  have heq : MeanRemainder.spectrum (Q ^ 2) S R G = fun ξ =>
      localized R (hat (fun x => W S x * theta (Q ^ 2) x) (potentialError G)) ξ +
      localized R (𝓕 e) ξ := by
    funext ξ
    have h := (WindowTail.split hS hg hε hl).2 ξ
    unfold MeanRemainder.spectrum localized
    rw [← mul_add, ← mul_add]
    congr 2
    unfold hat e
    exact sub_eq_iff_eq_add.mpr (by rw [sub_eq_iff_eq_add.mp h]; ring)
  rw [heq]
  refine MomentAlgebra.weaken (MomentAlgebra.add hp hu (MomentKernel.localize hp hk he)) (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right hr (by positivity :
    0 ≤ K * (2 * ((Q⁻¹) ^ (j+1) * Real.exp (-B * Q))))).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

end
end SedenionicHopf.MomentRemainder
