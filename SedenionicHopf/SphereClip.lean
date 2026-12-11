import SedenionicHopf.Chapter20SphereTree
import SedenionicHopf.SphereWindow
import SedenionicHopf.SphereHeight

/-!
# Clipping the spherical telescope in Theorem 20.19

At a fixed center the root retains a square root of the normalized input.
Each edge uses the hard cap instead. In both terms the translated weight
has exponent 4n and its mass is independent of the radius.
-/

namespace SedenionicHopf.SphereClip

open MeasureTheory EuclideanWirtinger Finset SphereWindow SphereHeight
  SphereTree SphereLevel OuterProjection

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def damp (s : Finset ι) (θ : ι → E) (a : ι → L²) (F : L²) (x : E) : ℂ :=
  ∑ i ∈ s, a i x * Complex.exp (-2 * project (θ i) F x)

theorem measurable_damp (s : Finset ι) (θ : ι → E) (a : ι → L²) (F : L²) :
    Measurable (damp s θ a F) := by
  apply Finset.measurable_sum
  intro i _
  exact (Lp.stronglyMeasurable (a i)).measurable.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Lp.stronglyMeasurable (project (θ i) F)).measurable))

def root (A : ℝ) (f : E → ℂ) (s : Finset ι) (a : ι → L²) (x : E) : ℝ :=
  Real.sqrt (‖f x‖ / A) * Real.sqrt (‖∑ i ∈ s, a i x‖ ^ 2)

def energy (s : Finset ι) (θ : ι → E) (a : ι → L²) (j : ℕ) (x : E) : ℝ :=
  Fsq s θ (mesh (j+1)) (fun i => a i x)

private theorem scalar {D k L : ℕ} {u b d C Z : ℝ} (G S : ℕ → ℝ)
    (hb : 1 ≤ b) (hu : 0 ≤ u) (hd : 0 ≤ d) (hχ : b^(D+k) * d ≤ C) (hZ : 0 ≤ Z) :
    d * u * (Z * Real.exp (-height D b u) +
      ∑ j ∈ range L, 2 * Real.exp (-height D b u) * Real.sqrt (G j) * Real.sqrt (S j)) ≤
    C * ((b^k)⁻¹ * (Real.sqrt u * Z) +
      ∑ j ∈ range L, 2 * (Real.sqrt ((b^k)⁻¹ * G j) * Real.sqrt (S j))) := by
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 ≤ C := le_trans (by positivity) hχ
  have hd' : d * b^D ≤ C * (b^k)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [pow_add] at hχ
    exact le_trans (le_of_eq (by ring)) hχ
  have h₁ : d * (u * Real.exp (-height D b u)) ≤ C * (b^k)⁻¹ * Real.sqrt u :=
    (mul_le_mul_of_nonneg_left (clip_root D hb hu) hd).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _))
  have h₂ := (mul_le_mul_of_nonneg_left ((clip (u := u) D hb).trans_le
    (min_le_right _ _)) hd).trans hd'
  rw [mul_add, mul_add C, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h₁ hZ).trans_eq (by ring))
  · have h₃ : (b^k)⁻¹ * Real.sqrt (G j) ≤ Real.sqrt ((b^k)⁻¹ * G j) := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr
        (by rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb)))
    have h₄ := (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (G j))).trans
      ((mul_assoc C _ _).trans_le (mul_le_mul_of_nonneg_left h₃ hc))
    have h₅ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg (S j))) (by norm_num : (0:ℝ) ≤ 2)
    exact le_trans (le_of_eq (by ring)) (h₅.trans_eq (by ring))

/-- Apply the translated cutoff to the root and every edge of the same tree. -/
theorem pointwise {D L : ℕ} {R A C : ℝ} {s : Finset ι} {θ : ι → E}
    {a : ι → L²} {F : L²} {f : E → ℂ} {χ : E → ℝ}
    (hR : 0 < R) (hA : 0 < A) (hχ : ∀ z, (1+‖z‖)^(D+4*n) * χ z^2 ≤ C)
    (y x : E) (ht : ‖damp s θ a F x‖ ≤
      ‖∑ i ∈ s, a i x‖ * Real.exp (-height D (bracket R y x) (‖f x‖ / A)) +
      ∑ j ∈ range L, 2 * Real.exp (-height D (bracket R y x) (‖f x‖ / A)) *
        Real.sqrt (energy s θ a j x) * Real.sqrt (Ssq s θ (mesh (j+1)) F x)) :
    χ (scaled R y x)^2 * ‖f x‖ * ‖damp s θ a F x‖ ≤
      C * A * (localize R (root A f s a) (y,x) +
        ∑ j ∈ range L, 2 * (Real.sqrt (localize R (energy s θ a j) (y,x)) *
          Real.sqrt (Ssq s θ (mesh (j+1)) F x))) := by
  have hc := hχ (scaled R y x)
  rw [scaled_norm hR] at hc
  have h := scalar (L := L) (D := D) (k := 4*n) (fun j => energy s θ a j x)
    (fun j => Ssq s θ (mesh (j+1)) F x) (one hR y x) (div_nonneg (norm_nonneg (f x)) hA.le)
    (sq_nonneg _) hc (norm_nonneg (∑ i ∈ s, a i x))
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans ?_
  unfold localize root
  rw [Real.sqrt_sq (norm_nonneg _), mul_comm C A, mul_assoc A]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hA.le)
  rw [← mul_assoc A, mul_left_comm A, mul_div_cancel₀ _ hA.ne']

end

end SedenionicHopf.SphereClip
