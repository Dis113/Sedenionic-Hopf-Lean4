import SedenionicHopf.OuterTests

/-!
# The damped test at a fixed center
-/

namespace SedenionicHopf.OuterClip

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterTests
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def damp (m : ℕ) (a w : ℕ → L²) (x : E) : ℂ :=
  ∑ i ∈ range (2^m), a i x * Complex.exp (-2 * w i x)

def root (p A : ℝ) (f : E → ℂ) (m : ℕ) (a : ℕ → L²) (x : E) : ℝ :=
  Real.sqrt (power p A f x) * Real.sqrt (‖total m a x‖ ^ 2)

theorem decay_bound (χ : 𝓢(E,ℝ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, (1 + ‖z‖)^(2*n) * χ z ^ 2 ≤ C := by
  let C := 2 ^ n * (Iic (n,0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) χ
  refine ⟨C^2,sq_nonneg _,fun z => ?_⟩
  have h : (1 + ‖z‖) ^ n * ‖χ z‖ ≤ C := by
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl χ z
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul,mul_comm n] at h'

variable {m : ℕ} {R A p C : ℝ} {f : E → ℂ} {a w : ℕ → L²} {χ : E → ℝ}

private theorem scalar {u b d F S Z : ℝ}
    (hb : 1 ≤ b) (hu : 0 ≤ u) (hp : 1 ≤ p) (hp' : p ≤ 2) (hd : 0 ≤ d)
    (hχ : b^44 * d ≤ C) (hZ : 0 ≤ Z) :
    d * u * (Real.exp (-height b u) * (Z + 2 * Real.sqrt F * Real.sqrt S)) ≤
      C * ((b^4)⁻¹ * (Real.sqrt (u^p) * Z) +
        2 * (Real.sqrt ((b^4)⁻¹ * F) * Real.sqrt S)) := by
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 ≤ C := le_trans (by positivity) hχ
  have hd' : d * b^40 ≤ C * (b^4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hχ
  have h1 : d * (u * Real.exp (-height b u)) ≤ C * (b^4)⁻¹ * Real.sqrt (u^p) := (mul_le_mul_of_nonneg_left (clip_root hb hu hp hp') hd).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))
  have h2 := (mul_le_mul_of_nonneg_left ((clip (u := u) hb).trans_le
    (min_le_right _ _)) hd).trans hd'
  have h3 : (b^4)⁻¹ * Real.sqrt F ≤ Real.sqrt ((b^4)⁻¹ * F) := by
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb)))
  calc
    _ = d * (u * Real.exp (-height b u)) * Z +
        2 * (d * (u * Real.exp (-height b u)) * Real.sqrt F * Real.sqrt S) := by ring
    _ ≤ C * (b^4)⁻¹ * Real.sqrt (u^p) * Z +
        2 * (C * (b^4)⁻¹ * Real.sqrt F * Real.sqrt S) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc C _ (Real.sqrt F)]
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc)
          (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))) (le_of_eq (by ring))

theorem pointwise (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hχ : ∀ z, (1 + ‖z‖)^44 * χ z ^ 2 ≤ C)
    (y x : E) (hw : ∀ i ∈ range (2^m), (w i x).re = H R A f (y,x) / 2) :
    χ (scaled R y x) ^ 2 * ‖f x‖ * ‖damp m a w x‖ ≤
      C * A * (localize R (root p A f m a) (y,x) +
        2 * (Real.sqrt (localize R (energy m a) (y,x)) *
          Real.sqrt (Ssq m (fun i => w i x)))) := by
  have hc := hχ (scaled R y x)
  rw [scaled_norm hR] at hc
  have h := scalar (F := Fsq m (fun i => a i x)) (S := Ssq m (fun i => w i x)) (one hR y x)
    (div_nonneg (norm_nonneg (f x)) hA.le) hp hp' (sq_nonneg _) hc
    (norm_nonneg (total m a x))
  refine (mul_le_mul_of_nonneg_left
    (damped m (fun i => a i x) (fun i => w i x) (H R A f (y,x)) hw)
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans ?_
  unfold localize root energy
  rw [Real.sqrt_sq (norm_nonneg _),mul_comm C A,mul_assoc A]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hA.le)
  unfold total H
  dsimp
  field_simp

end
end SedenionicHopf.OuterClip
