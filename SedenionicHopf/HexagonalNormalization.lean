import SedenionicHopf.HexagonalShell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Error propagation and normalization of the hexagonal profile

The logarithmic Hessian of a positive function and inversion of a
supremum each incur a second-order error in Proposition 20.7.
-/

namespace SedenionicHopf.HexagonalNormalization

open Real Filter HexagonalShell
open scoped Topology

noncomputable section

def r (d : ℕ) : ℝ := Real.exp (-π * d / Real.sqrt 3)

theorem r_pos (d : ℕ) : 0 < r d := Real.exp_pos _

theorem r_tendsto_zero : Tendsto r atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    0 (π / Real.sqrt 3) (by positivity)).comp tendsto_natCast_atTop_atTop
  unfold r
  simpa only [Function.comp_def, Real.rpow_zero, one_mul, ← neg_div, div_mul_eq_mul_div] using ht

theorem dr_tendsto_zero : Tendsto (fun d : ℕ => (d : ℝ) * r d) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    1 (π / Real.sqrt 3) (by positivity)).comp tendsto_natCast_atTop_atTop
  simpa only [r, Function.comp_def, Real.rpow_one, ← neg_div, div_mul_eq_mul_div] using ht

/-- Quantitative chain rule for the logarithmic correction. The variables
x and y denote the two phase derivatives of u, and l its hexagonal Laplacian. -/
theorem log_error_bound {u x y l h C r : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : 1 / 2 ≤ u) (he : |u - 1| ≤ C * r) (hx : |x| ≤ C * r)
    (hy : |y| ≤ C * r) (hl : |l + 2 * r * h| ≤ C * r ^ 3) (hh : |h| ≤ 3) :
    |l / u - (x ^ 2 - x * y + y ^ 2) / u ^ 2 + 2 * r * h| ≤ 32 * C ^ 2 * r ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  have hu0 : 0 < u := by linarith
  have hC2 : C ≤ C^2 := by nlinarith
  have hrr : C * r^3 ≤ C^2 * r^2 := by
    calc
      _ = (C * r) * r^2 := by ring
      _ ≤ C^2 * r^2 := by
        gcongr
        exact (mul_le_of_le_one_right hC0 hr1).trans hC2
  have hprod : |2 * r * h * (u - 1)| ≤ 6 * C^2 * r^2 := by
    simp only [abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * r * 3 * (C * r) := by gcongr
      _ = 6 * C * r^2 := by ring
      _ ≤ 6 * C^2 * r^2 := by gcongr
  have hL : |l / u + 2 * r * h| ≤ 14 * C^2 * r^2 := by
    rw [show l / u + 2 * r * h = ((l + 2 * r * h) + 2 * r * h * (u - 1)) / u
        by field_simp; ring, abs_div, abs_of_pos hu0]
    apply (div_le_iff₀ hu0).mpr
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ 14 * C^2 * r^2 * (1 / 2) := by linarith only [hl.trans hrr, hprod]
      _ ≤ 14 * C^2 * r^2 * u := by gcongr
  have hQ : |(x ^ 2 - x * y + y ^ 2) / u ^ 2| ≤ 12 * C^2 * r^2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hu0)]
    apply (div_le_iff₀ (sq_pos_of_pos hu0)).mpr
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ (|x^2| + |x*y|) + |y^2| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((C*r)^2 + (C*r)*(C*r)) + (C*r)^2 := by
        rw [abs_pow, abs_mul, abs_pow]
        gcongr
      _ = 12 * C^2 * r^2 * (1/2)^2 := by ring
      _ ≤ 12 * C^2 * r^2 * u^2 := by gcongr
  rw [sub_add_eq_add_sub]
  refine (abs_sub _ _).trans ?_
  linarith only [hL, hQ, sq_nonneg (C*r)]

variable {X : Type*} [Nonempty X]

/-- A uniform approximation controls the supremum from both sides. The lower
bound uses a point attaining the sharp trigonometric coefficient. -/
theorem sup_error {A B E : X → ℝ}
    (hsurj : ∀ a b : ℝ, ∃ x, A x = a ∧ B x = b) {d : ℕ} {C : ℝ}
    (hE : ∀ x, |E x - (1 - (2*π*d/t0)*r d*H d (A x) (B x))| ≤ C*d*r d^2) :
    |(⨆ x, E x) - (1 + coefficient d * d * r d)| ≤ C*d*r d^2 := by
  have hr := r_pos d
  have hup (x : X) : E x ≤ 1 + coefficient d * d * r d + C*d*r d^2 := by
    have h := mul_le_mul_of_nonneg_right (sharp_le d (A x) (B x))
      (show 0 ≤ (d : ℝ) * r d by positivity)
    have he := (abs_le.mp (hE x)).2
    simp only [div_eq_mul_inv] at he h
    linarith only [h, he]
  obtain ⟨a, b, he⟩ := sharp_attained d
  obtain ⟨x, ha, hb⟩ := hsurj a b
  have hbd : BddAbove (Set.range E) := ⟨_, Set.forall_mem_range.mpr hup⟩
  have hlow := (abs_le.mp (hE x)).1
  rw [ha, hb] at hlow
  rw [abs_le]
  constructor
  · rw [← he]
    simp only [div_eq_mul_inv] at hlow ⊢
    linarith only [hlow, le_ciSup hbd x]
  · linarith only [ciSup_le hup]

private theorem reciprocal_error {M x ε : ℝ} (hx : 0 ≤ x) (hε : ε ≤ 1/2)
    (hM : |M - (1+x)| ≤ ε) : 1/2 ≤ M ∧ |M⁻¹ - (1 - x)| ≤ 2*ε + x^2 := by
  have hε₀ := (abs_nonneg _).trans hM
  have hm : 1/2 ≤ M := by linarith only [hx, hε, (abs_le.mp hM).1]
  have hm₀ : 0 < M := by linarith
  have h1 : 0 < 1+x := by positivity
  refine ⟨hm, ?_⟩
  rw [show M⁻¹ - (1 - x) = ((1+x) - M) / (M*(1+x)) + x^2 / (1+x)
      by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos hm₀ h1)]
    apply (div_le_iff₀ (mul_pos hm₀ h1)).mpr
    calc
      _ ≤ ε := hM
      _ = 2 * ε * ((1/2)*1) := by ring
      _ ≤ 2 * ε * (M * (1+x)) := by gcongr; linarith
  · rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos h1]
    exact div_le_self (sq_nonneg _) (by linarith)

/-- Inverting the supremum retains the exact parity-dependent first-order
coefficient and gives an explicit uniform constant in the quadratic error. -/
theorem eventually_normalized_error {A B E : ℕ → X → ℝ}
    (hsurj : ∀ᶠ d in atTop, ∀ a b : ℝ, ∃ x, A d x = a ∧ B d x = b)
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ᶠ d in atTop, ∀ x,
      |E d x - (1 - (2*π*d/t0)*r d*H d (A d x) (B d x))| ≤ C*d*r d^2) :
    ∀ᶠ d in atTop, 1/2 ≤ (⨆ x, E d x) ∧
      |(⨆ x, E d x)⁻¹ - (1 - coefficient d * d * r d)| ≤
        (2*C + (4*Real.sqrt 3*π)^2)*d^2*r d^2 := by
  have ht : Tendsto (fun d : ℕ => C*d*r d^2) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, ← mul_assoc, sq] using
      (dr_tendsto_zero.mul r_tendsto_zero).const_mul C
  filter_upwards [hsurj, hE, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_ge_atTop (1 : ℕ)] with d hs hE' hε hd
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr := r_pos d
  have hc := coefficient_pos d
  obtain ⟨hm, hi⟩ := reciprocal_error (by positivity) hε.le (sup_error hs hE')
  refine ⟨hm, hi.trans ?_⟩
  have hdd : (d : ℝ) ≤ (d : ℝ)^2 := by nlinarith
  have hle := coefficient_le d
  calc
    _ ≤ 2 * (C*d^2*r d^2) + (4 * √3 * π * d * r d)^2 := by gcongr
    _ = _ := by ring

end

end SedenionicHopf.HexagonalNormalization
