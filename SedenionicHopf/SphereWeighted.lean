import SedenionicHopf.SphereLog
import SedenionicHopf.TubeStability

/-!
# Weighted logarithmic integral for the correction in Theorem 20.19

With m = 2n the two factors in Cauchy–Schwarz carry weights w^(-m)
and w^(N+m). Squaring them matches the translate integral from
`SphereWindow` and the fourth moment of the clipped logarithm.
-/

namespace SedenionicHopf.SphereWeighted

open MeasureTheory EuclideanWirtinger SphereWindow SphereLog
open OuterBudget (Bound)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n N D : ℕ} {R A C X : ℝ} {f : Source n → ℂ} {B : Source n → ℝ}

def weighted_log (N D : ℕ) (R A : ℝ) (f : Source n → ℂ) (B : Source n → ℝ)
    (t : Source n × Source n) := bracket R t.1 t.2 ^ N * B t.2 * H D R A f t ^ 2

private theorem cancel {b z u : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (N n : ℕ) :
    b^N * z * u^2 =
      Real.sqrt ((b^(4*n))⁻¹ * z^2) * Real.sqrt (b^(2*N+4*n) * u^4) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (show 0 ≤ b^N*z*u^2 by positivity)]
  congr 1
  rw [pow_add, mul_comm 2 N, pow_mul]
  field_simp
  ring

/-- The second inequality in the correction estimate, for any
nonnegative spatial function B with the required squared integral. -/
theorem correction (hn : 2 ≤ n) (hR : 0 < R) (hA : 0 < A)
    (hD : 2*N + 8*n ≤ D) (hf : Measurable f)
    (hi : Bound volume (fun x => ‖f x‖ / A) X) (hB : ∀ x, 0 ≤ B x)
    (hb : Bound volume (fun x => B x ^ 2) C) :
    Bound (plane n R) (weighted_log N D R A f B)
      (Real.sqrt (mass n * C) * Real.sqrt (24 * (mass n * X))) := by
  obtain ⟨ht,he⟩ := hy34 hn hR hA hf hi.1 (D := D)
    (k := 2*N + 4*n) (q := 4) (by omega) (by decide)
  norm_num [Nat.factorial] at he
  have hd : Bound (plane n R)
      (fun t => bracket R t.1 t.2 ^ (2*N + 4*n) * H D R A f t ^ 4)
      (24 * (mass n * X)) :=
    ⟨ht,fun _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one hR _ _)) _)
      (by positivity),he.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hi.2.2 (mass_nonneg n)) (by norm_num))⟩
  convert OuterBudget.pair (local_bound hn hR hb) hd using 1
  funext t
  exact cancel (u := H D R A f t) (zero_lt_one.trans_le (one hR t.1 t.2)) (hB t.2) N n

/-- Substitute the actual tube averages and the second packet bound of
`hopfpack39`. The line projection estimate is a separate obligation. -/
theorem tubes (hn : 2 ≤ n) (hR : 1 ≤ R) (hA : 0 < A)
    (hD : 2 * Tube.order n + 8*n ≤ D) (hf : Measurable f)
    (hi : Bound volume (fun x => ‖f x‖ / A) X)
    {ι : Type} (s : Finset ι) (a : ι → Lp ℂ 2 (volume : Measure (Source n)))
    (θ : ι → Source n) {U V : ℝ}
    (hb : Integrable (fun x => (∑ i ∈ s, TubeStability.average R (a i) (θ i) x)^2))
    (he : (∫ x, (∑ i ∈ s, TubeStability.average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * V) :
    Bound (plane n R) (weighted_log (Tube.order n) D R A f
      (fun x => ∑ i ∈ s, TubeStability.average R (a i) (θ i) x))
      (Real.sqrt (mass n * (U * R^(2*n-2) * V)) * Real.sqrt (24 * (mass n * X))) :=
  correction hn (zero_lt_one.trans_le hR) hA hD hf hi
    (fun x => Finset.sum_nonneg fun i _ => TubeStability.nonneg hR (a i) (θ i) x)
    ⟨hb, fun _ => sq_nonneg _, he⟩

/-- Isolate the dependence on M and V. The coefficient uses only the
mass L of the fixed weight and the constant U from the tube estimate. -/
theorem normalized_cost {L U M V : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (ε A : ℝ) :
    Real.sqrt (L * (U * M * V)) * Real.sqrt (24 * (L * (V * ε / A))) =
      Real.sqrt (24 * L^2 * U) * V * Real.sqrt (M * ε / A) := by
  calc
    _ = Real.sqrt (24 * L^2 * U * V^2 * (M * ε / A)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hV]

/-- The weighted integral in the second correction inequality of 20.19,
with M = R^(2n-2). The constant is independent of the annulus and threshold. -/
theorem normalized (hn : 2 ≤ n) (hR : 1 ≤ R) (hA : 0 < A)
    (hD : 2 * Tube.order n + 8*n ≤ D) (hf : Measurable f)
    {U V ε : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hi : Bound volume (fun x => ‖f x‖ / A) (V * ε / A))
    {ι : Type} (s : Finset ι) (a : ι → Lp ℂ 2 (volume : Measure (Source n)))
    (θ : ι → Source n)
    (hb : Integrable (fun x => (∑ i ∈ s, TubeStability.average R (a i) (θ i) x)^2))
    (he : (∫ x, (∑ i ∈ s, TubeStability.average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * V) :
    Bound (plane n R) (weighted_log (Tube.order n) D R A f
      (fun x => ∑ i ∈ s, TubeStability.average R (a i) (θ i) x))
      (Real.sqrt (24 * (mass n)^2 * U) * V * Real.sqrt (R^(2*n-2) * ε / A)) := by
  have h := tubes hn hR hA hD hf hi s a θ hb he
  rwa [normalized_cost (mass_nonneg n) hU (pow_nonneg (zero_le_one.trans hR) _) hV] at h

end
end SedenionicHopf.SphereWeighted
