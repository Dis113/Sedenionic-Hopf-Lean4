import SedenionicHopf.QuadraticUpper
import SedenionicHopf.TriangularShell

/-!
# A uniform planar theta competitor for Corollary 20.20

The one-dimensional discrepancy matrix has a single diagonal entry.
Estimating its six shortest modes before any averaging gives a uniform
bound for an actual map into the prescribed projective space.
-/

namespace SedenionicHopf.MomentTheta

open Filter EuclideanWirtinger PolarizedMultiplier ProjectiveHolomorphic
  MetricDiscrepancy TriangularShell
open scoped Real InnerProductSpace

noncomputable section

private theorem modes (d : ℕ) {e : ℝ} (he : 0 ≤ e)
    (t : (Fin 2 → ℤ) → ℝ) (u : Source 1) (hu : ‖u‖ = 1) :
    |∑ r ∈ shell, (-π * (d : ℝ) * e * (chi d B r).re) *
        Real.cos (t r) * ‖⟪point basis r,u⟫_ℂ‖ ^ 2| ≤
      12 * π / √3 * d * e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ shell, π * d * e * (2 / √3) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hv : ‖⟪point basis r,u⟫_ℂ‖ ^ 2 ≤ 2 / √3 := by
        rw [← (mem_shell r).mp hr]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_inner_le_norm _ _).trans_eq (by rw [hu,mul_one])) 2
      have ha : |(-π * (d : ℝ) * e * (chi d B r).re)| = π * d * e := by
        rw [abs_mul, QuadraticUpper.abs_re_chi, mul_one, neg_mul, neg_mul, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [abs_mul, abs_mul, ha, abs_of_nonneg (sq_nonneg ‖⟪point basis r,u⟫_ℂ‖)]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
        hv (sq_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, card_shell, nsmul_eq_mul]; norm_num; ring

/-- A uniform estimate keeping the explicit contribution of the six
shortest triangular modes separate from the additive remainder. -/
theorem upper_additive :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
      ∃ f : Source 1 → Projectivization ℂ (Source d),
        (∀ x, HasHolomorphicLiftAt f x) ∧
        ∀ x, hs f x ≤ (12 * π / √3 * d + C) * Real.exp (-(π / √3) * d) := by
  obtain ⟨C,hC,h⟩ := QuadraticDirectional.estimate basis B (by positivity : 0 < 2 / √3)
    minimum shell mem_shell integral volume_basis
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with d hd
  rw [Nat.pow_one] at hd
  simp only [show π * (2 / √3) / 2 = π / √3 by ring] at hd
  obtain ⟨f,hf,hbound⟩ := hd
  refine ⟨f,hf,fun x => ?_⟩
  let u : Source 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hx := hbound x u hu.le
  have hm := modes d (Real.exp_pos (-(π / √3) * (d : ℝ))).le
    (fun r => 2 * π * d * (⟪point basis r,(√(d : ℝ))⁻¹ • x⟫_ℂ).im) u hu
  rw [hs, Fin.sum_univ_one, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
    form_self (hf x), Complex.norm_real, Real.norm_eq_abs, add_mul, add_comm]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hx)).trans
    (add_le_add le_rfl hm)

/-- A single holomorphic projective map for each sufficiently large
target dimension works simultaneously at every source point. -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∃ f : Source 1 → Projectivization ℂ (Source d),
        (∀ x, HasHolomorphicLiftAt f x) ∧
        ∀ x, hs f x ≤ C * d * Real.exp (-(π / √3) * d) := by
  obtain ⟨C,hC,h⟩ := upper_additive
  refine ⟨12 * π / √3 + C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with d hd hd'
  obtain ⟨f,hf,hx⟩ := hd
  refine ⟨f,hf,fun x => (hx x).trans ?_⟩
  rw [add_mul (12 * π / √3) C]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (le_mul_of_one_le_right hC (by exact_mod_cast hd'))) (Real.exp_nonneg _)

end
end SedenionicHopf.MomentTheta
