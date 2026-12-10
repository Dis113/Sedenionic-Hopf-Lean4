import SedenionicHopf.WindowAveraging
import SedenionicHopf.WindowVolumeRatio
import SedenionicHopf.GaussianWindowNorms

/-!
# The center of the Gaussian window preceding Lemma 20.9

For all positive real exponents, a single center gives the weighted
integral estimate and the local mean estimate. For p ≥ 1 the polynomial
loss of the normalized local norm can be taken uniformly in p. The
relative boundary loss has explicit constant 80 n √n.
-/

namespace SedenionicHopf.GaussianWindowCenter

open Set MeasureTheory Metric EuclideanWirtinger GaussianWindowNorms
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {p S Q : ℝ}

/-- The normalized p-th mean of a nonnegative function on a ball. -/
def pMean (h : Source n → ℝ) (p r : ℝ) : ℝ :=
  ((∫ x in ball (0 : Source n) r, h x ^ p) /
    volume.real (ball (0 : Source n) r)) ^ p⁻¹

/-- The exact integral of the p-th power of the manuscript's window. -/
theorem window_mass (n : ℕ) (hS : 0 < S) (hp : 0 < p) :
    Integrable (fun x : Source n => W S x ^ p) ∧
      (∫ x : Source n, W S x ^ p) = (2 / p) ^ n * (S ^ 2 / 2) ^ n := by
  have he (x : Source n) : W S x ^ p = Real.exp (-π * ‖x‖ ^ 2 / (S ^ 2 / p)) := by
    rw [W, ← Real.exp_mul]
    congr 1
    field_simp
  simp_rw [he]
  rw [← mul_pow, show 2 / p * (S ^ 2 / 2) = S ^ 2 / p by ring]
  exact gaussian (by positivity)

variable [NeZero n]

/-- Select a center at distance greater than 20√n T from the boundary.
The estimate for the smaller window uses the exact inverse volume
fraction. The estimate on the larger local ball has no boundary loss. -/
theorem exact_center {T R : ℝ} (hT : 0 < T) (hR : 20 * Real.sqrt (n : ℝ) * T < R)
    (hS : 0 < S) (hp : 0 < p) {h : Source n → ℝ}
    (h0 : ∀ z ∈ ball (0 : Source n) R, 0 ≤ h z)
    (hi : IntegrableOn (fun z => h z ^ p) (ball (0 : Source n) R)) :
    let A := 20 * Real.sqrt (n : ℝ) * T
    let E := pMean h p R
    ∃ c ∈ ball (0 : Source n) (R - A),
      closedBall c A ⊆ ball 0 R ∧
      IntegrableOn (fun y => h (c + y) ^ p) (ball (0 : Source n) A) ∧
      IntegrableOn (fun y => W S y ^ p * h (c + y) ^ p) (ball (0 : Source n) T) ∧
      (∫ y in ball (0 : Source n) T, W S y ^ p * h (c + y) ^ p) ≤
        (R / (R - A)) ^ (2 * n) * ((2 / p) ^ n * (S ^ 2 / 2) ^ n) * E ^ p ∧
      (∫ y in ball (0 : Source n) A, h (c + y) ^ p) / volume.real (ball (0 : Source n) A) ≤
        (R / A) ^ (2 * n) * E ^ p := by
  have hn : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hA : T ≤ 20 * Real.sqrt (n : ℝ) * T := le_mul_of_one_le_left hT.le (by linarith)
  have heven (x : Source n) : W S (-x) ^ p = W S x ^ p := by simp [W]
  have hpos (x : Source n) : 0 ≤ W S x ^ p := Real.rpow_nonneg (Real.exp_pos _).le _
  have hle (x : Source n) : W S x ^ p ≤ 1 := by
    rw [W, ← Real.exp_mul]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)) hp.le
  have hh (x) (hx : x ∈ ball (0 : Source n) R) := Real.rpow_nonneg (h0 x hx) p
  have hE : pMean h p R ^ p =
      (∫ x in ball (0 : Source n) R, h x ^ p) / volume.real (ball (0 : Source n) R) :=
    Real.rpow_inv_rpow (div_nonneg (setIntegral_nonneg measurableSet_ball hh)
      measureReal_nonneg) hp.ne'
  obtain ⟨hw, hm⟩ := window_mass n hS hp
  obtain ⟨c,hc,hsub,hint,hwint,hweighted,hlocal⟩ := WindowAveraging.exists_center
    (hT.trans_le hA) hR hA heven hw hpos hle hi hh
  rw [hm] at hweighted
  dsimp only
  rw [hE]
  exact ⟨c,hc,hsub,hint,hwint,hweighted,hlocal⟩

/-- Explicit boundary factor for the radii Q² and Q³, with the local
normalized norm bounded by a polynomial independent of p ≥ 1. -/
theorem choose_center (hQ : 80 * n * Real.sqrt (n : ℝ) ≤ Q)
    (hS : 0 < S) (hp : 1 ≤ p) {h : Source n → ℝ}
    (h0 : ∀ z ∈ ball (0 : Source n) (Q ^ 3), 0 ≤ h z)
    (hi : IntegrableOn (fun z => h z ^ p) (ball (0 : Source n) (Q ^ 3))) :
    let T := Q ^ 2
    let A := 20 * Real.sqrt (n : ℝ) * T
    let E := pMean h p (Q ^ 3)
    ∃ c ∈ ball (0 : Source n) (Q ^ 3 - A),
      closedBall c A ⊆ ball 0 (Q ^ 3) ∧
      IntegrableOn (fun y => h (c + y) ^ p) (ball (0 : Source n) A) ∧
      IntegrableOn (fun y => W S y ^ p * h (c + y) ^ p) (ball (0 : Source n) T) ∧
      (∫ y in ball (0 : Source n) T, W S y ^ p * h (c + y) ^ p) ≤
        (1 + 80 * n * Real.sqrt (n : ℝ) / Q) * ((2 / p) ^ n * (S ^ 2 / 2) ^ n) * E ^ p ∧
      pMean (fun y => h (c + y)) p A ≤ (Q / (20 * Real.sqrt (n : ℝ))) ^ (2 * n) * E := by
  obtain ⟨hq, hR, hloss⟩ := WindowVolumeRatio.ratio_le hQ
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨c,hc,hsub,hint,hwint,hweighted,hlocal⟩ :=
    exact_center (pow_pos hq 2) hR hS hp' h0 hi
  intro T A E
  have hA : 0 < A := by
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    unfold A T
    positivity
  have hE : 0 ≤ E := Real.rpow_nonneg (div_nonneg
    (setIntegral_nonneg measurableSet_ball (fun z hz => Real.rpow_nonneg (h0 z hz) p))
    measureReal_nonneg) _
  refine ⟨c,hc,hsub,hint,hwint,hweighted.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss (by positivity))
      (Real.rpow_nonneg hE _)
  have hh (y) (hy : y ∈ ball (0 : Source n) A) : 0 ≤ h (c + y) ^ p := by
    apply Real.rpow_nonneg
    apply h0
    exact hsub (by simpa [mem_closedBall,dist_eq_norm] using (mem_ball_zero_iff.mp hy).le)
  have hmean := Real.rpow_le_rpow (div_nonneg (setIntegral_nonneg measurableSet_ball hh)
    measureReal_nonneg) hlocal (inv_nonneg.mpr hp'.le)
  have he : Q ^ 3 / A = Q / (20 * Real.sqrt (n : ℝ)) := by
    dsimp [A,T]
    rw [show Q ^ 3 = Q * Q ^ 2 by ring, mul_div_mul_right _ _ (pow_ne_zero 2 hq.ne')]
  have hge : 1 ≤ (Q ^ 3 / A) ^ (2 * n) := one_le_pow₀ ((one_le_div hA).mpr hR.le)
  let D := (Q ^ 3 / A) ^ (2 * n)
  have hd : 0 ≤ D := zero_le_one.trans hge
  refine hmean.trans ?_
  change (D * E ^ p) ^ p⁻¹ ≤ _
  rw [Real.mul_rpow hd (Real.rpow_nonneg hE _), Real.rpow_rpow_inv hE hp'.ne', ← he]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hge (inv_le_one_of_one_le₀ hp)) hE

end
end SedenionicHopf.GaussianWindowCenter
