import SedenionicHopf.EllipticThetaSections
import SedenionicHopf.HexagonalTail

/-!
# Fourier expansion of the elliptic theta diagonal

In the squared norm, write the two frequencies as `l + dp` and `l`.
Poisson summation in `l` then gives the signed Fourier coefficients in
Proposition 20.7. The half-integral shift contributes the parity sign.
-/

namespace SedenionicHopf.EllipticThetaFourier

open Complex Real EllipticThetaSections
open scoped ComplexConjugate

noncomputable section

private def reindex (d : ℕ) [NeZero d] : Fin d × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun x := (x.2.1 - x.2.2, (Int.divModEquiv d).symm (x.2.2, x.1))
  invFun y := ((Int.divModEquiv d y.2).2, y.1 + (Int.divModEquiv d y.2).1,
    (Int.divModEquiv d y.2).1)
  left_inv := by rintro ⟨j, m, n⟩; simp only [Equiv.apply_symm_apply, sub_add_cancel]
  right_inv := by rintro ⟨p, l⟩; simp only [Equiv.symm_apply_apply, add_sub_cancel_right, Prod.mk.eta]

variable {d : ℕ} {τ : ℂ}

/-- The squared sections, reindexed by difference and second frequency. -/
private def pair (d : ℕ) (τ z : ℂ) (k : ℤ × ℤ) :=
  term d (k.2 + d * k.1) τ z * conj (term d k.2 τ z)

private theorem pair_reindex [NeZero d] (τ z : ℂ) (j : Fin d) (m n : ℤ) :
    pair d τ z (reindex d (j, m, n)) =
    term d (j.val + d * m) τ z * conj (term d (j.val + d * n) τ z) := by
  change term d (n * d + j.val + d * (m - n)) τ z *
    conj (term d (n * d + j.val) τ z) = _
  ring_nf

private theorem summable_pair [NeZero d] (hτ : 0 < τ.im) (z : ℂ) :
    Summable (pair d τ z) := by
  rw [← (reindex d).summable_iff, ← summable_norm_iff]
  refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun j ↦ ?_, .of_finite⟩
  have hs := (summable_term j hτ z).norm
  refine (hs.mul_of_nonneg hs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr ?_
  rintro ⟨m, n⟩
  simp only [Function.comp_apply, pair_reindex, norm_mul, norm_conj]

private theorem sum_sq [NeZero d] (hτ : 0 < τ.im) (z : ℂ) :
    (↑(∑ j : Fin d, ‖theta d j τ z‖ ^ 2) : ℂ) =
      ∑' p : ℤ, ∑' l : ℤ, pair d τ z (p, l) := by
  have hs : Summable (pair d τ z) := summable_pair hτ z
  rw [← hs.tsum_prod, ← (reindex d).tsum_eq, ← Function.comp_def,
    ((reindex d).summable_iff.mpr hs).tsum_prod, tsum_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Complex.sq_norm, ← mul_conj, theta, conj_tsum]
  have h := (summable_term j hτ z).norm
  rw [tsum_mul_tsum_of_summable_norm h (by simpa only [norm_conj] using h :
    Summable (fun n : ℤ ↦ ‖conj (term d (j.val + d * n) τ z)‖))]
  exact tsum_congr (fun ⟨m, n⟩ ↦ (pair_reindex τ z j m n).symm)

/-- A shifted Gaussian with a linear phase. -/
private def gaussian (a b c : ℝ) (l : ℤ) :=
  cexp (-π * a * (l + (b : ℂ)) ^ 2 + 2 * π * I * c * (l + (b : ℂ)))

private def dual (a b c : ℝ) (q : ℤ) :=
  cexp (-π / (a : ℂ) * (q - (c : ℂ)) ^ 2 + 2 * π * I * q * b)

private theorem poisson {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (Real.sqrt a : ℂ) * ∑' l : ℤ, gaussian a b c l =
      ∑' q : ℤ, dual a b c q := by
  let C : ℂ := -π * a * (b : ℂ) ^ 2 + 2 * π * I * c * b
  let D : ℂ := -a * (b : ℂ) + I * c
  have h : (∑' l : ℤ, gaussian a b c l) =
      cexp C * ∑' l : ℤ, cexp (-π * a * (l : ℂ) ^ 2 + 2 * π * D * l) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun l ↦ ?_)
    rw [gaussian, ← Complex.exp_add]
    congr 1
    dsimp [C, D]
    ring
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : (Real.sqrt a : ℂ) * (1 / (a : ℂ) ^ (1 / 2 : ℂ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ha.le]
    push_cast
    exact mul_one_div_cancel (Complex.cpow_ne_zero_iff.mpr (Or.inl ha'))
  rw [h, Complex.tsum_exp_neg_quadratic (show 0 < (a : ℂ).re from ha) D,
    mul_left_comm, ← mul_assoc _ (1 / _), hs, one_mul, ← tsum_mul_left]
  refine tsum_congr (fun q ↦ ?_)
  rw [dual, ← Complex.exp_add]
  congr 1
  dsimp [C, D]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_four, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
  ring

private theorem summable_dual {a : ℝ} (ha : 0 < a) (b c : ℝ) : Summable (dual a b c) := by
  have ht : 0 < ((1 / (a : ℂ)) * I).im := by
    rw [mul_I_im, ← ofReal_one, ← ofReal_div, ofReal_re]
    positivity
  refine ((hasSum_jacobiTheta₂_term (b - c / (a : ℂ) * I) ht).summable.mul_left
    (cexp (-π / (a : ℂ) * c ^ 2))).congr (fun q ↦ ?_)
  rw [dual, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

private def center (d : ℕ) (τ z : ℂ) (p : ℤ) : ℝ :=
  d * (p : ℝ) / 2 + d * z.im / τ.im

private def outer (d : ℕ) (τ z : ℂ) (p : ℤ) : ℂ :=
  cexp (-π * τ.im * d * (p : ℂ) ^ 2 / 2 +
    2 * π * I * d * p * (z.re - τ.re * (z.im : ℂ) / τ.im))

private theorem weighted_pair (hd : 0 < d) (hτ : 0 < τ.im) (z : ℂ) (p l : ℤ) :
    (↑(Real.exp (-2 * π * d * z.im ^ 2 / τ.im)) : ℂ) * pair d τ z (p, l) =
      outer d τ z p * gaussian (2 * τ.im / d) (center d τ z p) (τ.re * p) l := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  simp only [pair, term, outer, gaussian, center, ofReal_exp, ← exp_conj,
    map_add, map_mul, map_div₀, map_pow, conj_I, conj_ofReal, map_natCast, map_intCast,
    map_ofNat, ← Complex.exp_add]
  congr 1
  push_cast
  have h1 : τ = (τ.re : ℂ) + τ.im * I := (re_add_im τ).symm
  have h2 : z = (z.re : ℂ) + z.im * I := (re_add_im z).symm
  conv_lhs =>
    rw [add_assoc]
    arg 2
    rw [h1, h2]
    simp only [map_add, map_mul, conj_I, conj_ofReal]
  field_simp (disch := simp [ht, hd', hd.ne', hτ.ne']) only
  ring_nf
  simp only [I_sq]
  ring

/-- The first angular coordinate `2π d ξ`. -/
def angleA (d : ℕ) (τ z : ℂ) : ℝ := 2 * π * d * (z.re - τ.re * z.im / τ.im)

/-- The second angular coordinate `2π d η`. -/
def angleB (d : ℕ) (τ z : ℂ) : ℝ := 2 * π * d * (z.im / τ.im)

/-- The Gaussian decay exponent at frequency `(p,q)`. -/
def decay (d : ℕ) (τ : ℂ) (p q : ℤ) : ℝ :=
  -π * d / (2 * τ.im) * ((q - τ.re * p)^2 + (τ.im * p)^2)

private theorem dual_real (hd : 0 < d) (hτ : 0 < τ.im) (z : ℂ) (p q : ℤ) :
    (outer d τ z p * dual (2 * τ.im / d) (center d τ z p) (τ.re * p) q).re =
      Real.exp (decay d τ p q) * ((-1 : ℝ) ^ ((d : ℤ) * p * q) *
        Real.cos (p * angleA d τ z + q * angleB d τ z)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h : outer d τ z p * dual (2 * τ.im / d) (center d τ z p) (τ.re * p) q =
      (Real.exp (decay d τ p q) : ℂ) * (((-1 : ℝ) ^ ((d : ℤ) * p * q) : ℝ) *
        cexp (↑(p * angleA d τ z + q * angleB d τ z) * I)) := by
    rw [ofReal_exp, ofReal_zpow, ofReal_neg, ofReal_one, ← Complex.exp_pi_mul_I,
      ← Complex.exp_int_mul, outer, dual, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    unfold decay center angleA angleB
    push_cast
    field_simp (disch := simp [ht, hd', hd.ne', hτ.ne']) only
    ring
  rw [h, re_ofReal_mul, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem poisson_row (hd : 0 < d) (hτ : 0 < τ.im) (z : ℂ) (p : ℤ) :
    ((Real.sqrt (2 * τ.im / d) : ℂ) *
      ((↑(Real.exp (-2 * π * d * z.im ^ 2 / τ.im)) : ℂ) *
        ∑' l : ℤ, pair d τ z (p, l))).re =
      ∑' q : ℤ, Real.exp (decay d τ p q) * ((-1 : ℝ) ^ ((d : ℤ) * p * q) *
        Real.cos (p * angleA d τ z + q * angleB d τ z)) := by
  have ha : 0 < 2 * τ.im / d := by positivity
  rw [← tsum_mul_left]
  simp_rw [weighted_pair hd hτ]
  rw [tsum_mul_left, mul_left_comm, poisson ha, ← tsum_mul_left,
    Complex.re_tsum ((summable_dual ha _ _).mul_left _)]
  exact tsum_congr (dual_real hd hτ z p)

/-- The real Fourier expansion for an arbitrary point of the upper half-plane.
The order of the sums records the application of Poisson summation. -/
theorem diagonal_eq_fourier (hd : 0 < d) (hτ : 0 < τ.im) (z : ℂ) :
    diagonal d τ z = ∑' p : ℤ, ∑' q : ℤ,
      Real.exp (decay d τ p q) * ((-1 : ℝ) ^ ((d : ℤ) * p * q) *
        Real.cos (p * angleA d τ z + q * angleB d τ z)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  rw [← Complex.ofReal_re (diagonal d τ z), diagonal, ofReal_mul, ofReal_mul,
    sum_sq hτ, mul_assoc, ← tsum_mul_left, ← tsum_mul_left,
    Complex.re_tsum (((summable_pair (d := d) hτ z).prod.mul_left _).mul_left _)]
  exact tsum_congr (poisson_row hd hτ z)

/-- Both independent angular coordinates can be prescribed. -/
theorem exists_angles (hd : 0 < d) (hτ : 0 < τ.im) (A B : ℝ) :
    ∃ z : ℂ, angleA d τ z = A ∧ angleB d τ z = B := by
  let a := 2 * π * d
  have ha : a ≠ 0 := by unfold a; positivity
  let x := A / a + τ.re * (B / a)
  let y := τ.im * (B / a)
  refine ⟨(x : ℂ) + y * I, ?_, ?_⟩
  · simp only [angleA, add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im,
      neg_zero, zero_add, add_zero]
    change a * (x - τ.re * y / τ.im) = A
    rw [show τ.re * y / τ.im = τ.re * (B / a) by
      unfold y; rw [mul_left_comm, mul_div_cancel_left₀ _ hτ.ne']]
    exact (congrArg (a * ·) (add_sub_cancel_right _ _)).trans (mul_div_cancel₀ _ ha)
  · simp only [angleB, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    change a * (y / τ.im) = B
    rw [show y / τ.im = B / a from mul_div_cancel_left₀ _ hτ.ne', mul_div_cancel₀ _ ha]

/-- The hexagonal modulus. -/
def hexTau : ℂ := (↑(1 / 2 : ℝ) : ℂ) + HexagonalShell.t0 * I

theorem hexTau_re : hexTau.re = 1 / 2 := by simp [hexTau]

theorem hexTau_im : hexTau.im = HexagonalShell.t0 := by simp [hexTau]

theorem hexTau_im_pos : 0 < hexTau.im := hexTau_im.symm ▸ HexagonalShell.t0_pos

theorem decay_hexTau (d : ℕ) (p q : ℤ) :
    decay d hexTau p q = -(π * d / Real.sqrt 3) * HexagonalShell.normSq (p, q) := by
  rw [decay, hexTau_re, hexTau_im, HexagonalShell.t0, HexagonalShell.normSq]
  simp only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num), neg_mul, neg_div]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The actual weighted sum of squares of the `d` entire sections is exactly
the signed hexagonal Fourier series, with the angles from the lattice coordinates. -/
theorem diagonal_eq_series (hd : 0 < d) (z : ℂ) :
    diagonal d hexTau z = HexagonalTail.series d (π * d / Real.sqrt 3)
      (angleA d hexTau z) (angleB d hexTau z) := by
  rw [diagonal_eq_fourier hd hexTau_im_pos, HexagonalTail.series,
    (HexagonalTail.summable_series d
      (show 0 < π * d / Real.sqrt 3 by positivity) _ _).tsum_prod]
  simp only [decay_hexTau, HexagonalShell.mode]

/-- Quantitative first-shell approximation for the genuine section diagonal. -/
theorem diagonal_shell_error (hd : 0 < d) (ha : 1 ≤ π * d / Real.sqrt 3) (z : ℂ) :
    let r := Real.exp (-(π * d / Real.sqrt 3))
    |diagonal d hexTau z - (1 + 2 * r * HexagonalShell.H d
      (angleA d hexTau z) (angleB d hexTau z))| ≤ HexagonalTail.tailConst 0 0 * r ^ 3 := by
  dsimp only
  rw [diagonal_eq_series hd]
  exact HexagonalTail.series_sub_le d ha _ _

end

end SedenionicHopf.EllipticThetaFourier
