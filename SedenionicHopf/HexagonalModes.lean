import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first Fourier shell of the hexagonal theta system

This file formalizes the discrete shell and trigonometric extremum used in
Proposition 20.7 of *Sedenionic Hopf Geometry and Quantum Identifiability*
(version 4.2, pp. 250–251). The variables are the integer Fourier indices
and the two real phases after combining pairs of opposite frequencies.
-/

namespace SedenionicHopf.Brody

/-- Squared length in the hexagonal basis with shortest length one. -/
def hexagonalNormSq (p q : ℤ) : ℤ := p ^ 2 - p * q + q ^ 2

private theorem coord_bounds {x : ℤ} (hx : 3 * x ^ 2 ≤ 8) :
    -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra h
    have h' : x ≤ -2 := by omega
    nlinarith only [hx, h', sq_nonneg (x + 2)]
  · by_contra h
    have h' : 2 ≤ x := by omega
    nlinarith only [hx, h', sq_nonneg (x - 2)]

private theorem small_shell_bounds {p q : ℤ} (h : hexagonalNormSq p q ≤ 2) :
    (-1 ≤ p ∧ p ≤ 1) ∧ (-1 ≤ q ∧ q ≤ 1) := by
  unfold hexagonalNormSq at h
  exact ⟨coord_bounds (by nlinarith only [h, sq_nonneg (2 * q - p)]),
         coord_bounds (by nlinarith only [h, sq_nonneg (2 * p - q)])⟩

/-- The six Fourier indices of the first nonconstant shell. -/
theorem hexagonalNormSq_eq_one_iff (p q : ℤ) :
    hexagonalNormSq p q = 1 ↔
      (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨
      (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = -1) ∨
      (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  constructor
  · intro h
    obtain ⟨⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩⟩ :=
      small_shell_bounds (p := p) (q := q) (by omega)
    interval_cases p <;> interval_cases q <;> norm_num [hexagonalNormSq] at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [hexagonalNormSq]

/-- Once the zero and first shells have been removed, squared lengths
are at least three. This is the separation used for the Fourier remainder. -/
theorem hexagonalNormSq_tail {p q : ℤ} (hne : (p, q) ≠ (0, 0))
    (h₁ : hexagonalNormSq p q ≠ 1) : 3 ≤ hexagonalNormSq p q := by
  by_contra h
  obtain ⟨⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩⟩ :=
    small_shell_bounds (p := p) (q := q) (by omega)
  interval_cases p <;> interval_cases q <;> norm_num [hexagonalNormSq] at *

/-- The trigonometric polynomial H_d from Proposition 20.7. -/
noncomputable def hexagonalModes (d : ℕ) (A B : ℝ) : ℝ :=
  Real.cos A + Real.cos B + (-1 : ℝ) ^ d * Real.cos (A + B)

private theorem modes_even (k : ℕ) (A B : ℝ) :
    hexagonalModes (2 * k) A B = Real.cos A + Real.cos B + Real.cos (A + B) := by
  norm_num [hexagonalModes, pow_mul]

private theorem modes_odd (k : ℕ) (A B : ℝ) :
    hexagonalModes (2 * k + 1) A B = Real.cos A + Real.cos B - Real.cos (A + B) := by
  norm_num [hexagonalModes, pow_add, pow_mul, sub_eq_add_neg]

/-- The real sum-of-squares identity for three unit phases. -/
theorem hexagonalModes_even_sos (k : ℕ) (A B : ℝ) :
    3 + 2 * hexagonalModes (2 * k) A B =
      (1 + Real.cos A + Real.cos B) ^ 2 + (Real.sin A - Real.sin B) ^ 2 := by
  rw [modes_even, Real.cos_add]
  nlinarith only [Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B]

/-- In even degree the lower bound is attained at A = B = 2π/3. -/
theorem hexagonalModes_even_minimum (k : ℕ) :
    IsLeast (Set.range (fun x : ℝ × ℝ => hexagonalModes (2 * k) x.1 x.2))
      (-(3 / 2 : ℝ)) := by
  constructor
  · let t : ℝ := 2 * Real.pi / 3
    have ht : Real.cos t = -(1 / 2 : ℝ) := by
      have harg : t = Real.pi - Real.pi / 3 := by dsimp [t]; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsum : Real.cos (t + t) = -(1 / 2 : ℝ) := by
      rw [← two_mul, Real.cos_two_mul, ht]
      norm_num
    refine ⟨(t, t), ?_⟩
    change hexagonalModes (2 * k) t t = _
    rw [modes_even, ht, hsum]
    norm_num
  · rintro y ⟨⟨A, B⟩, rfl⟩
    change -(3 / 2 : ℝ) ≤ hexagonalModes (2 * k) A B
    nlinarith only [hexagonalModes_even_sos k A B,
      sq_nonneg (1 + Real.cos A + Real.cos B), sq_nonneg (Real.sin A - Real.sin B)]

/-- In odd degree the lower bound is attained at A = B = π. -/
theorem hexagonalModes_odd_minimum (k : ℕ) :
    IsLeast (Set.range (fun x : ℝ × ℝ => hexagonalModes (2 * k + 1) x.1 x.2))
      (-3 : ℝ) := by
  constructor
  · refine ⟨(Real.pi, Real.pi), ?_⟩
    change hexagonalModes (2 * k + 1) Real.pi Real.pi = _
    rw [modes_odd, ← two_mul Real.pi, Real.cos_two_mul, Real.cos_pi]
    norm_num
  · rintro y ⟨⟨A, B⟩, rfl⟩
    change (-3 : ℝ) ≤ hexagonalModes (2 * k + 1) A B
    rw [modes_odd]
    linarith only [Real.neg_one_le_cos A, Real.neg_one_le_cos B, Real.cos_le_one (A + B)]


/-- Fourier coefficient outside the zero and shortest shells, with a complex
multiplier (for instance the phase, or a differentiated phase). -/
noncomputable def hexagonalTailTerm (t : ℝ) (w : ℤ × ℤ → ℂ) (v : ℤ × ℤ) : ℂ :=
  if v = (0, 0) ∨ hexagonalNormSq v.1 v.2 = 1 then 0
  else (Real.exp (-t * (hexagonalNormSq v.1 v.2 : ℝ)) : ℂ) * w v

private noncomputable def coordinateMajorant (k : ℕ) (u : ℤ) : ℝ :=
  (u.natAbs : ℝ) ^ k * Real.exp (-(1 / 2 : ℝ) * u.natAbs)

private theorem coordinateMajorant_nonneg (k : ℕ) (u : ℤ) :
    0 ≤ coordinateMajorant k u := by
  unfold coordinateMajorant
  positivity

private theorem coordinateMajorant_summable (k : ℕ) : Summable (coordinateMajorant k) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul k (r := (1 / 2 : ℝ)) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [coordinateMajorant] using h

private theorem hexagonalNormSq_controls_coords (p q : ℤ) :
    (p.natAbs : ℝ) + (q.natAbs : ℝ) ≤ 2 * (hexagonalNormSq p q : ℝ) := by
  have h : (p.natAbs : ℤ) + (q.natAbs : ℤ) ≤ 2 * hexagonalNormSq p q := by
    unfold hexagonalNormSq
    nlinarith only [Int.natAbs_le_self_sq p, Int.natAbs_le_self_sq q, sq_nonneg (p - q)]
  have hc := (Int.cast_le (R := ℝ)).2 h
  push_cast at hc
  simpa only [Int.cast_natAbs, Int.cast_abs] using hc

/-- A uniform absolute tail estimate for the theta expansion in Proposition
20.7. The constant depends only on the two orders a and b. With t = πd/√3
the factor exp(-3t) is the manuscript's r_d³. Taking a+b ≤ 2 covers all
Fourier coefficient weights arising from up to two phase derivatives. -/
theorem hexagonalTail_bound (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ w : ℤ × ℤ → ℂ,
      (∀ v, ‖w v‖ ≤ (v.1.natAbs : ℝ) ^ a * (v.2.natAbs : ℝ) ^ b) →
      Summable (fun v => ‖hexagonalTailTerm t w v‖) ∧
      (∑' v, ‖hexagonalTailTerm t w v‖) ≤ C * Real.exp (-3 * t) := by
  let g (v : ℤ × ℤ) := coordinateMajorant a v.1 * coordinateMajorant b v.2
  have hg : Summable g :=
    (coordinateMajorant_summable a).mul_of_nonneg (coordinateMajorant_summable b)
      (coordinateMajorant_nonneg a) (coordinateMajorant_nonneg b)
  have hg₀ (v : ℤ × ℤ) : 0 ≤ g v :=
    mul_nonneg (coordinateMajorant_nonneg a v.1) (coordinateMajorant_nonneg b v.2)
  have htotal : 0 ≤ ∑' v, g v := tsum_nonneg hg₀
  refine ⟨1 + Real.exp 3 * ∑' v, g v, by positivity, ?_⟩
  intro t ht w hw
  let s := Real.exp (3 - 3 * t)
  have hs (v : ℤ × ℤ) : ‖hexagonalTailTerm t w v‖ ≤ s * g v := by
    by_cases hskip : v = (0, 0) ∨ hexagonalNormSq v.1 v.2 = 1
    · rw [hexagonalTailTerm, if_pos hskip, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (hg₀ v)
    · have htail : 3 ≤ hexagonalNormSq v.1 v.2 :=
        hexagonalNormSq_tail (fun hv => hskip (Or.inl (by simpa using hv)))
          (fun h => hskip (Or.inr h))
      have hn : (3 : ℝ) ≤ (hexagonalNormSq v.1 v.2 : ℝ) := by exact_mod_cast htail
      have he : -t * (hexagonalNormSq v.1 v.2 : ℝ) ≤
          (3 - 3 * t) + (-(1 / 2 : ℝ) * v.1.natAbs) + (-(1 / 2 : ℝ) * v.2.natAbs) := by
        nlinarith only [hexagonalNormSq_controls_coords v.1 v.2,
          mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hn)]
      rw [hexagonalTailTerm, if_neg hskip, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp ((3 - 3 * t) + (-(1 / 2 : ℝ) * v.1.natAbs) +
               (-(1 / 2 : ℝ) * v.2.natAbs)) *
               ((v.1.natAbs : ℝ) ^ a * (v.2.natAbs : ℝ) ^ b) :=
          mul_le_mul (Real.exp_le_exp.mpr he) (hw v) (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by simp only [Real.exp_add, s, g, coordinateMajorant]; ring
  have hsg := hg.mul_left s
  have hsum : Summable fun v => ‖hexagonalTailTerm t w v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hs hsg
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' v, s * g v := hsum.tsum_mono hsg hs
    _ = s * ∑' v, g v := hg.tsum_mul_left s
    _ ≤ _ := by
      dsimp only [s]
      rw [sub_eq_add_neg, Real.exp_add]
      rw [show -(3 * t) = -3 * t by ring]
      nlinarith only [Real.exp_pos (-3 * t)]

/-- A uniform error in the first-shell approximation changes the supremum by
at most the same error. No maximum of the perturbed function is assumed. -/
private theorem peak_approx {α : Type*} {f h : α → ℝ} {m k ε : ℝ}
    (hm : IsLeast (Set.range h) m) (hk : 0 ≤ k)
    (herr : ∀ x, |f x - (1 - k * h x)| ≤ ε) :
    |sSup (Set.range f) - (1 - k * m)| ≤ ε := by
  obtain ⟨x₀, hx₀⟩ := hm.1
  have hub (x : α) : f x ≤ 1 - k * m + ε := by
    have hx := mul_le_mul_of_nonneg_left (hm.2 (Set.mem_range_self x)) hk
    linarith only [hx, (abs_le.mp (herr x)).2]
  have hupper : ∀ y ∈ Set.range f, y ≤ 1 - k * m + ε := by
    rintro y ⟨x, rfl⟩
    exact hub x
  have hb : BddAbove (Set.range f) := ⟨_, hupper⟩
  have hsup := le_csSup hb (Set.mem_range_self x₀)
  have hlow := (abs_le.mp (herr x₀)).1
  rw [hx₀] at hlow
  have hhi := csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨x₀⟩) hupper
  exact abs_le.mpr ⟨by linarith only [hsup, hlow], by linarith only [hhi]⟩

private theorem hex_scale_eq :
    2 * Real.pi / (Real.sqrt 3 / 2) = 4 / 3 * Real.sqrt 3 * Real.pi := by
  have hpos : 0 < Real.sqrt (3 : ℝ) / 2 := by positivity
  apply (div_eq_iff hpos.ne').2
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  linear_combination -(2 / 3 : ℝ) * Real.pi * hs

/-- Extract the even-degree coefficient 2√3π from a uniform first-shell
energy estimate, with s standing for d r_d. -/
theorem hexagonal_even_peak {f : ℝ × ℝ → ℝ} (k : ℕ) {s ε : ℝ}
    (hs : 0 ≤ s) (he : ∀ x : ℝ × ℝ,
      |f x - (1 - (2 * Real.pi / (Real.sqrt 3 / 2) * s) *
        hexagonalModes (2 * k) x.1 x.2)| ≤ ε) :
    |sSup (Set.range f) - (1 + 2 * Real.sqrt 3 * Real.pi * s)| ≤ ε := by
  have h := peak_approx (hexagonalModes_even_minimum k) (by positivity) he
  rw [hex_scale_eq] at h
  convert h using 1
  ring_nf

/-- Extract the odd-degree coefficient 4√3π from the same estimate. -/
theorem hexagonal_odd_peak {f : ℝ × ℝ → ℝ} (k : ℕ) {s ε : ℝ}
    (hs : 0 ≤ s) (he : ∀ x : ℝ × ℝ,
      |f x - (1 - (2 * Real.pi / (Real.sqrt 3 / 2) * s) *
        hexagonalModes (2 * k + 1) x.1 x.2)| ≤ ε) :
    |sSup (Set.range f) - (1 + 4 * Real.sqrt 3 * Real.pi * s)| ≤ ε := by
  have h := peak_approx (hexagonalModes_odd_minimum k) (by positivity) he
  rw [hex_scale_eq] at h
  convert h using 1
  ring_nf

/-- Quantitative passage from the peak of the mean-normalized energy to
its reciprocal, the mean energy after rescaling the independent variable.
If the peak is 1 + a + O(ε), its reciprocal is 1 - a + O(a² + ε). -/
theorem reciprocal_peak_error {M a ε : ℝ} (hM : 1 / 2 ≤ M)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (he : |M - (1 + a)| ≤ ε) :
    |1 / M - (1 - a)| ≤ 2 * (a ^ 2 + ε) := by
  have hp : 0 < M := by linarith
  have he₀ : 0 ≤ ε := (abs_nonneg _).trans he
  have hid : 1 / M - (1 - a) = (a ^ 2 - (1 - a) * (M - (1 + a))) / M := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hp]
  calc
    _ ≤ (a ^ 2 + ε) / M := by
      apply (div_le_div_iff_of_pos_right hp).2
      calc
        _ ≤ |a ^ 2| + |(1 - a) * (M - (1 + a))| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (a ^ 2) ((1 - a) * (M - (1 + a)))
        _ = a ^ 2 + (1 - a) * |M - (1 + a)| := by
          rw [abs_of_nonneg (sq_nonneg a), abs_mul, abs_of_nonneg (sub_nonneg.mpr ha₁)]
        _ ≤ _ := by
          have h := mul_nonneg ha (abs_nonneg (M - (1 + a)))
          linarith only [h, he]
    _ ≤ _ := by
      apply (div_le_iff₀ hp).2
      nlinarith only [mul_nonneg (add_nonneg (sq_nonneg a) he₀) (sub_nonneg.mpr hM)]

end SedenionicHopf.Brody
