import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An axis estimate for a holomorphic function on a rectangle

A quadratic harmonic correction dominates both vertical edges and costs
at most one in the exponent on the central axis when `2*A*H^2 ≤ T^2`.
The argument applies the maximum modulus principle to a holomorphic
product, allowing the function to vanish anywhere in the rectangle.
-/

namespace SedenionicHopf.RectangleMaximum

open Set Metric

noncomputable section

/-- Closed rectangle with base on the real axis, half-width T and height H. -/
def box (T H : ℝ) : Set ℂ := {t | |t.re| ≤ T ∧ 0 ≤ t.im ∧ t.im ≤ H}

private theorem closed_box (T H : ℝ) : IsClosed (box T H) :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

private theorem bounded_box (T H : ℝ) : Bornology.IsBounded (box T H) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := T + H)).subset ?_
  intro t ht
  rw [mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im t).trans
    (add_le_add ht.1 ((abs_of_nonneg ht.2.1).le.trans ht.2.2))

private theorem edges {T H : ℝ} {t : ℂ} (ht : t ∈ frontier (box T H)) :
    t ∈ box T H ∧ (t.im = 0 ∨ t.im = H ∨ |t.re| = T) := by
  have h : t ∈ box T H := (closed_box T H).closure_eq ▸ ht.1
  refine ⟨h, ?_⟩
  by_contra! h'
  have ho : IsOpen {z : ℂ | |z.re| < T ∧ 0 < z.im ∧ z.im < H} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hs : {z : ℂ | |z.re| < T ∧ 0 < z.im ∧ z.im < H} ⊆ box T H :=
    fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  exact ht.2 (interior_maximal hs ho
    ⟨lt_of_le_of_ne h.1 h'.2.2, lt_of_le_of_ne h.2.1 h'.1.symm, lt_of_le_of_ne h.2.2 h'.2.1⟩)

private def barrier (T H A : ℝ) (t : ℂ) : ℂ :=
  -(A : ℂ) - ((2 * A / H : ℝ) : ℂ) * Complex.I * t +
    ((2 * A / T ^ 2 : ℝ) : ℂ) * (t ^ 2 + ((H ^ 2 : ℝ) : ℂ))

private theorem barrier_re (T H A : ℝ) (t : ℂ) :
    (barrier T H A t).re = -A + 2 * A * t.im / H +
      (2 * A / T ^ 2) * (t.re ^ 2 + (H ^ 2 - t.im ^ 2)) := by
  simp only [barrier, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, pow_two]
  ring

private theorem edge_bound {T H A : ℝ} (hT : 0 < T) (hH : 0 < H) (hA : 0 ≤ A)
    {t : ℂ} (ht : t ∈ frontier (box T H)) :
    (-A ≤ (barrier T H A t).re) ∧ (t.im ≠ 0 → A ≤ (barrier T H A t).re) := by
  obtain ⟨hm, hedges⟩ := edges ht
  have him : 0 ≤ t.im := hm.2.1
  have hsq : 0 ≤ H ^ 2 - t.im ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ him hm.2.2 2)
  have hq : 0 ≤ 2 * A / T ^ 2 := by positivity
  have hcor : 0 ≤ 2 * A / T ^ 2 * (t.re ^ 2 + (H ^ 2 - t.im ^ 2)) :=
    mul_nonneg hq (add_nonneg (sq_nonneg _) hsq)
  have hlin : 0 ≤ 2 * A * t.im / H := by positivity
  rw [barrier_re]
  constructor
  · exact le_trans (le_add_of_nonneg_right hlin) (le_add_of_nonneg_right hcor)
  intro hn
  rcases hedges.resolve_left hn with htop | hside
  · have hlin' : 2 * A * t.im / H = 2 * A := by rw [htop, mul_div_cancel_right₀ _ hH.ne']
    linarith
  · have hr : t.re ^ 2 = T ^ 2 := by rw [← hside, sq_abs]
    have hside' : 2 * A / T ^ 2 * t.re ^ 2 = 2 * A := by
      rw [hr, div_mul_cancel₀ _ (pow_ne_zero _ hT.ne')]
    rw [mul_add, hside']
    linarith [mul_nonneg hq hsq]

/-- A lower-edge bound with exponent -A and a global bound with exponent A
give an affine exponent on the central axis, with an additive loss of one. -/
theorem axis_bound {T H A K : ℝ} (hT : 0 < T) (hH : 0 < H) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hscale : 2 * A * H ^ 2 ≤ T ^ 2) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (box T H))
    (hbase : ∀ t ∈ box T H, t.im = 0 → ‖F t‖ ≤ K * Real.exp (-A))
    (hall : ∀ t ∈ box T H, ‖F t‖ ≤ K * Real.exp A)
    {y : ℝ} (hy : 0 ≤ y) (hyH : y ≤ H) :
    ‖F ((y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-A + 2 * A * y / H + 1) := by
  let L := barrier T H A
  let g := fun t => F t * Complex.exp (-L t)
  have hL : Differentiable ℂ L := by
    unfold L barrier
    fun_prop
  have hg : DiffContOnCl ℂ g (box T H) := by
    apply DifferentiableOn.diffContOnCl
    rw [(closed_box T H).closure_eq]
    exact hF.mul hL.neg.cexp.differentiableOn
  have hn (t : ℂ) : ‖g t‖ = ‖F t‖ / Real.exp (L t).re := by
    unfold g
    rw [norm_mul, Complex.norm_exp, Complex.neg_re,
      Real.exp_neg, div_eq_mul_inv]
  have he (t : ℂ) (ht : t ∈ frontier (box T H)) : ‖g t‖ ≤ K := by
    rw [hn, div_le_iff₀ (Real.exp_pos _)]
    obtain ⟨hb, hu⟩ := edge_bound hT hH hA ht
    by_cases h : t.im = 0
    · exact (hbase t (edges ht).1 h).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hK)
    · exact (hall t (edges ht).1).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu h)) hK)
  have hz : (y : ℂ) * Complex.I ∈ box T H := by
    simpa [box, Complex.mul_re, Complex.mul_im] using And.intro hT.le (And.intro hy hyH)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (bounded_box T H) hg he
    (subset_closure hz)
  rw [hn, div_le_iff₀ (Real.exp_pos _)] at hmax
  refine hmax.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
  unfold L
  rw [barrier_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  apply add_le_add_left
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hT 2), one_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)) hscale

end
end SedenionicHopf.RectangleMaximum
