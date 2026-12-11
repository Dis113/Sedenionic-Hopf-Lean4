import SedenionicHopf.SphereHeight
import SedenionicHopf.SphereWindow

/-!
# Weighted logarithmic moments for the higher-dimensional test in 20.19

Write m = 2n. With D = 2N + 4m + 10, every weight up to 2N + 2m
leaves at least 2m powers of decay in the normalized center integral.
-/

namespace SedenionicHopf.SphereLog

open MeasureTheory Filter EuclideanWirtinger SphereWindow SphereHeight
open OuterBudget (Bound)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n D : ℕ} {R A X : ℝ} {f : Source n → ℂ}

def H (D : ℕ) (R A : ℝ) (f : Source n → ℂ) (t : Source n × Source n) : ℝ :=
  height D (bracket R t.1 t.2) (‖f t.2‖ / A)

theorem measurable (D : ℕ) (R A : ℝ) (hf : Measurable f) : Measurable (H D R A f) := by
  unfold H height bracket
  fun_prop

/-- Every fixed center gives a function with all positive integral moments. -/
theorem slice (hD : 4*n ≤ D) (hR : 0 < R) (hA : 0 < A)
    (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖ / A)) {q : ℕ} (hq : 0 < q)
    (y : Source n) : Integrable fun x => H D R A f (y,x) ^ q := by
  have hm := (measurable D R A hf).comp (measurable_const (a := y) |>.prodMk measurable_id)
  refine (hi.const_mul (q.factorial : ℝ)).mono' (hm.pow_const q).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hb := one hR y x
  have hu := div_nonneg (norm_nonneg (f x)) hA.le
  have ht := moment hb hu (show 0 + 4*n ≤ D by rwa [zero_add]) hq
  rw [pow_zero, one_mul] at ht
  rw [H, Real.norm_of_nonneg (pow_nonneg (nonneg _ _ _) _)]
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    hu (inv_le_one_of_one_le₀ (one_le_pow₀ hb))) (by positivity))

/-- The input to the positive-frequency projections exists for every y. -/
theorem exists_height (hD : 4*n ≤ D) (hR : 0 < R) (hA : 0 < A)
    (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖ / A)) (y : Source n) :
    ∃ F : Lp ℂ 2 (volume : Measure (Source n)), ∀ᵐ x, F x = (H D R A f (y,x) : ℂ) := by
  let u : Source n → ℂ := fun x => (H D R A f (y,x) : ℂ)
  have hu : MemLp u 2 := by
    have hm := (measurable D R A hf).comp (measurable_const (a := y) |>.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp
      hm).aestronglyMeasurable).mpr
    simpa only [u, Function.comp_def, id_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      using slice hD hR hA hf hi (q := 2) (by decide) y
  exact ⟨hu.toLp u, hu.coeFn_toLp⟩

/-- The weighted moment estimate (hy34) at p = 1, including q = 2 and q = 4. -/
theorem hy34 (hn : 2 ≤ n) (hR : 0 < R) (hA : 0 < A)
    (hf : Measurable f) (hi : Integrable (fun x => ‖f x‖ / A))
    {k q : ℕ} (hk : k + 4*n ≤ D) (hq : 0 < q) :
    Integrable (fun t => bracket R t.1 t.2 ^ k * H D R A f t ^ q) (plane n R) ∧
    (∫ t, bracket R t.1 t.2 ^ k * H D R A f t ^ q ∂plane n R) ≤
      q.factorial * (mass n * ∫ x, ‖f x‖ / A) := by
  obtain ⟨hw, he⟩ := weighted hn hR hi
  have hle (t : Source n × Source n) :
      bracket R t.1 t.2 ^ k * H D R A f t ^ q ≤
        q.factorial * ((bracket R t.1 t.2 ^ (4*n))⁻¹ * (‖f t.2‖ / A)) :=
    moment (one hR _ _) (div_nonneg (norm_nonneg _) hA.le) hk hq
  have hs : Measurable fun t : Source n × Source n =>
      bracket R t.1 t.2 ^ k * H D R A f t ^ q := by
    have hm := measurable D R A hf
    unfold bracket
    fun_prop
  have hu := hw.const_mul (q.factorial : ℝ)
  have h := hu.mono' hs.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [H, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one hR _ _)) _)
      (pow_nonneg (nonneg _ _ _) _))]
    exact hle t)
  refine ⟨h, (integral_mono h hu hle).trans_eq ?_⟩
  rw [integral_const_mul, he]

theorem square (hn : 2 ≤ n) (hD : 4*n ≤ D) (hR : 0 < R) (hA : 0 < A)
    (hf : Measurable f) (hi : Bound volume (fun x => ‖f x‖ / A) X) :
    Bound (plane n R) (fun t => H D R A f t ^ 2) (2 * (mass n * X)) := by
  obtain ⟨ht,he⟩ := hy34 hn hR hA hf hi.1 (k := 0) (q := 2)
    (show 0 + 4*n ≤ D by rwa [zero_add]) (by decide)
  simp only [pow_zero, one_mul] at ht he
  norm_num [Nat.factorial] at he
  exact ⟨ht, fun _ => sq_nonneg _, he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi.2.2 (mass_nonneg n)) (by norm_num))⟩

end
end SedenionicHopf.SphereLog
