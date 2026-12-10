import SedenionicHopf.Chapter20FourierTransfer

/-!
# Reduction of the sharp rate in Theorem 20.1

A lattice estimate at the integer scale gives a lower limit at the real
dimension scale. If an admissible Fourier test has the matching exponent,
Theorem 20.5 supplies the opposite bound and the full limit follows.
The lattice estimate and the matching test are explicit hypotheses.
-/

namespace SedenionicHopf.SharpRateReduction

open Filter EuclideanWirtinger ExponentialAbsorption ProjectiveCapacity
  Chapter20FourierTransfer FourierTestMargin
open scoped FourierTransform Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} [NeZero n]

private theorem remove_floor {C B Q : ℝ} (hC : 0 < C) (hQ : 0 < Q) :
    C * (⌊Q⌋₊ : ℝ) * Real.exp (-B * (⌊Q⌋₊ : ℝ)) ≤
      (C * Real.exp |B|) * Q ^ 1 * Real.exp (-B * Q) := by
  have hle := Nat.floor_le hQ.le
  have herror : B * (Q - (⌊Q⌋₊ : ℝ)) ≤ |B| := by
    calc
      _ ≤ |B| * 1 := mul_le_mul (le_abs_self B) (by linarith [Nat.lt_floor_add_one Q])
        (sub_nonneg.mpr hle) (abs_nonneg _)
      _ = _ := mul_one _
  calc
    _ ≤ C * Q * Real.exp (|B| + -B * Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hle hC.le)
        (Real.exp_le_exp.mpr (by linarith only [herror])) (Real.exp_pos _).le
        (mul_nonneg hC.le hQ.le)
    _ = _ := by rw [Real.exp_add, pow_one]; ring

private theorem eventually_lower {B C : ℝ} (hC : 0 < C)
    (hgap : ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-B * q))
    (hpos : ∀ᶠ d : ℕ in atTop, 0 < 1 - capacity n d) {b : ℝ} (hb : b < B) :
    ∀ᶠ d : ℕ in atTop, b ≤ -Real.log (1 - capacity n d) / dimensionScale n d := by
  have ht := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  have hl := ht.eventually (eventually_pow_mul_exp_le (C * Real.exp |B|) 1 hb)
  filter_upwards [hgap, hpos, hl, eventually_gt_atTop (0 : ℕ)] with d hd hρ he hdpos
  have hQ := dimensionScale_pos n hdpos
  have hu : 1 - capacity n d ≤ Real.exp (-b * dimensionScale n d) :=
    hd.trans ((remove_floor (B := B) hC hQ).trans he)
  have hlog := Real.log_le_log hρ hu
  rw [Real.log_exp] at hlog
  exact (le_div_iff₀ hQ).mpr (by linarith only [hlog])

/-- The estimate of Proposition 20.6 implies the liminf bound at its
own exponent. The elementary Fourier test guarantees a positive gap
for all sufficiently large target dimensions. -/
theorem liminf_of_lattice_bound {B C : ℝ} (hC : 0 < C)
    (hgap : ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-B * q)) :
    B ≤ Filter.liminf (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d) atTop := by
  have hb := CapacityRate.eventually_rate_bounds n (elementary_capacity_bound n) zero_lt_one
  apply le_of_forall_pos_le_add
  intro ε hε
  apply sub_le_iff_le_add.mp
  refine le_liminf_of_le
    (isCoboundedUnder_ge_of_eventually_le atTop (hb.mono fun _ h => h.2.2)) ?_
  exact eventually_lower hC hgap (hb.mono fun _ h => h.1) (sub_lt_self _ hε)

/-- A test and a lattice estimate with the same exponent force convergence
of the normalized logarithmic capacity gap to that exponent. -/
theorem limit_of_lattice_bound {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    {C : ℝ} (hC : 0 < C)
    (hgap : ∀ᶠ d : ℕ in atTop, let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
      1 - capacity n d ≤ C * q * Real.exp (-exponent a * q)) :
    Tendsto (fun d : ℕ => -Real.log (1 - capacity n d) / dimensionScale n d)
      atTop (𝓝 (exponent a)) := by
  have hb := eventually_capacity_bound ha h0 haReal haSign
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨c, hbc, hc⟩ := exists_between h
    exact (eventually_lower hC hgap (hb.mono fun _ h' => h'.1) hc).mono
      fun _ he => hbc.trans_le he
  · intro b h
    obtain ⟨c, hc, hcb⟩ := exists_between h
    filter_upwards [CapacityRate.eventually_rate_bounds n hb (sub_pos.mpr hc)] with d hd
    exact hd.2.2.trans_lt (by linarith only [hcb])

end
end SedenionicHopf.SharpRateReduction
