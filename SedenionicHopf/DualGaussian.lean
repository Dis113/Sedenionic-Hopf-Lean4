import SedenionicHopf.BargmannInput
import SedenionicHopf.GaussianWindowNorms
import SedenionicHopf.GaussianSchwartz
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Weighted derivatives of the shifted frequency Gaussian in equation dual33

The chain rule bounds all derivatives by polynomial factors times the
original Gaussian. Absorbing those factors leaves a Gaussian with fixed
width for the entire range of the parameter.
-/

namespace SedenionicHopf.DualGaussian

open MeasureTheory Metric Filter EuclideanWirtinger
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n m k : ℕ} {R lam : ℝ}

def base (lam : ℝ) (x : Source n) : ℝ := Real.exp (-π * ‖x‖ ^ 2 / (2 * lam))

/-- The actual Gaussian in the Fourier identity of Lemma 20.9. -/
def G (lam : ℝ) (h ξ : Source n) : ℝ :=
  base lam (ξ - lam • (ComplexStructure.canonical n).J h)

theorem smooth (lam : ℝ) (h : Source n) : ContDiff ℝ ∞ (G lam h) :=
  Real.contDiff_exp.comp ((contDiff_const.mul
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

private theorem exp_norm (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : iteratedDeriv i Real.exp = Real.exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul i 1
  rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]

private theorem split_exp (hl : 1 ≤ lam) (hu : lam ≤ 2) (r : ℝ) :
    Real.exp (-π * r ^ 2 / (2 * lam)) ≤
      Real.exp (-(π / 8) * r ^ 2) * Real.exp (-π * r ^ 2 / 8) := by
  have hl' : 0 < lam := by linarith
  rw [← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ -π * r ^ 2 / (2 * 2) := by
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by ring

theorem derivative (n k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, 1 ≤ lam → lam ≤ 2 → ∀ x : Source n,
      (1 + ‖x‖) ^ m * ‖iteratedFDeriv ℝ k (base lam) x‖ ≤
        C * Real.exp (-π * ‖x‖ ^ 2 / 8) := by
  let q := fun x : Source n => -π * ‖x‖ ^ 2
  have hq : Function.HasTemperateGrowth q := by
    simpa only [q, zero_add] using
      GaussianSchwartz.hasTemperateGrowth_affine_norm_sq (V := Source n) 0 (-π)
  obtain ⟨l,A,hA,ha⟩ := hq.norm_iteratedFDeriv_le_uniform_aux k
  refine ⟨(k.factorial : ℝ) * (A + 1) ^ k *
    Real.exp (((m + l * k : ℕ) : ℝ) ^ 2 / (4 * (π / 8))), by positivity, ?_⟩
  intro lam hl hu x
  have hl' : 0 < lam := by linarith
  let a := (2 * lam)⁻¹
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let D := (A + 1) * (1 + ‖x‖) ^ l
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  have he : base (n := n) lam = Real.exp ∘ (a • q) := by
    funext y
    simp only [Function.comp_apply, base, Pi.smul_apply, smul_eq_mul, a, q, inv_mul_eq_div]
  have hd : ‖iteratedFDeriv ℝ k (base lam) x‖ ≤
      (k.factorial : ℝ) * base lam x * D ^ k := by
    rw [he]
    apply norm_iteratedFDeriv_comp_le Real.contDiff_exp
      (contDiff_const.smul hq.1) (by exact_mod_cast le_top) x
    · intro i _
      exact (exp_norm i _).le
    · intro i hi hik
      have hi' : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      rw [iteratedFDeriv_const_smul_apply' (hq.1.of_le hi').contDiffAt, norm_smul,
        Real.norm_of_nonneg ha₀]
      refine (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans ((ha i hik x).trans ?_)
      refine le_trans ?_ (le_self_pow₀ hD (by omega : i ≠ 0))
      unfold D
      gcongr
      linarith
  have ht := (mul_le_mul_of_nonneg_left (split_exp hl hu ‖x‖)
    (by positivity : 0 ≤ (1 + ‖x‖) ^ (m + l * k)))
  rw [← mul_assoc] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_right
    (GaussianSchwartz.polynomial_weight_gaussian_le (by positivity : 0 < π / 8)
      (m + l * k) (norm_nonneg x)) (Real.exp_nonneg _))
  calc
    _ ≤ (1 + ‖x‖) ^ m * ((k.factorial : ℝ) * base lam x * D ^ k) := by gcongr
    _ = (k.factorial : ℝ) * (A + 1) ^ k *
        ((1 + ‖x‖) ^ (m + l * k) * Real.exp (-π * ‖x‖ ^ 2 / (2 * lam))) := by
      unfold D base
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := by rw [mul_assoc ((k.factorial : ℝ) * _)]; exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- The shift in the h integral. Its sign uses J² = −1. -/
def center (lam : ℝ) (ξ : Source n) : Source n :=
  (1 / lam) • (ComplexStructure.canonical n).J ξ

private theorem distance (hl : 1 ≤ lam) (h ξ : Source n) :
    ‖h + center lam ξ‖ ≤ ‖ξ - lam • (ComplexStructure.canonical n).J h‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    GaussianCorrelationConsequences.rotated_shift_norm_sq _ (by linarith : lam ≠ 0)]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)

private theorem weight (hr : 1 ≤ R) (hl : 1 ≤ lam) (h ξ : Source n) (hx : ‖ξ‖ ≤ 3 * R) :
    1 + ‖h‖ / R ≤ 4 * (1 + ‖ξ - lam • (ComplexStructure.canonical n).J h‖) := by
  let v := lam • (ComplexStructure.canonical n).J h
  have hr' : 0 < R := by linarith
  have hl' : 0 ≤ lam := by linarith
  have hv : ‖h‖ ≤ ‖v‖ := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg hl', ComplexStructure.norm_J]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  have ht := norm_sub_le ξ (ξ - v)
  rw [sub_sub_cancel] at ht
  have hs := mul_le_mul_of_nonneg_left hr (norm_nonneg (ξ - v))
  change 1 + ‖h‖ / R ≤ 4 * (1 + ‖ξ - v‖)
  rw [← le_sub_iff_add_le', div_le_iff₀ hr']
  nlinarith [norm_nonneg (ξ - v)]

/-- Every polynomial h weight is absorbed on the support of the shell. -/
theorem shifted (n k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      ∀ h ξ : Source n, ‖ξ‖ ≤ 3 * R →
        (1 + ‖h‖ / R) ^ m * ‖iteratedFDeriv ℝ k (G lam h) ξ‖ ≤
          C * Real.exp (-π * ‖h + center lam ξ‖ ^ 2 / 8) := by
  obtain ⟨A,hA,ha⟩ := derivative n k m
  refine ⟨4 ^ m * A, by positivity, ?_⟩
  intro R lam hr hl hu h ξ hx
  have hr' : 0 < R := by linarith
  unfold G
  rw [iteratedFDeriv_comp_sub]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (weight hr hl h ξ hx) m) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ha hl hu _).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _)
      (distance hl h ξ) 2) (neg_nonpos.mpr Real.pi_pos.le)) (by norm_num)

end
end SedenionicHopf.DualGaussian
