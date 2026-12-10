import SedenionicHopf.Chapter20LowFrequency
import SedenionicHopf.FourierScaling

/-!
# Sign decomposition for the shell in Lemma 20.10

The test, evaluated at the rotated and rescaled frequency, is nonpositive
above the shell. Below the shell its upper bound at the origin suffices.
The closed inner boundary may be counted in both majorants. No boundary
regularity or vanishing on the shell is needed.
-/

namespace SedenionicHopf.ShellSplit

open Filter MeasureTheory EuclideanWirtinger BargmannInput BargmannLinearization
  WindowDecay FourierScaling FourierPositive GaussianCorrelationConsequences
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {a : SchwartzMap (Source n) ℂ}

/-- The normalized mass on the closed shell, weighted by the positive part
of the real test. A radial test depends only on √s/R in this expression. -/
def shell (a : SchwartzMap (Source n) ℂ) (T S R : ℝ) (G : Source n → Source d) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let z (ξ : Source n) := -((1 / lam) • (ComplexStructure.canonical n).J ξ)
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  ((S ^ 2 / 2) ^ n)⁻¹ * ∫ ξ in U,
    max (a (R⁻¹ • z ξ)).re 0 * Real.exp (π * lam * s ξ) * ‖b ξ‖ ^ 2

private theorem majorize {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u s w : X → ℝ} {A c r : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : Measurable s) (hu : AEStronglyMeasurable u ν) (hi : Integrable w ν)
    (hw : ∀ x, 0 ≤ w x) (hA : 0 ≤ A) (hb : ∀ x, |u x| ≤ A)
    (hn : ∀ x, r ≤ s x → u x ≤ 0) :
    c * (∫ ξ, u ξ * w ξ ∂ν) ≤
      A * (∫ ξ in {x | s x ≤ r / 2}, w ξ ∂ν) +
        ∫ ξ in {x | r / 2 ≤ s x ∧ s x ≤ r}, max (u ξ) 0 * w ξ ∂ν := by
  let L := {x | s x ≤ r / 2}
  let U := {x | r / 2 ≤ s x ∧ s x ≤ r}
  have hl : MeasurableSet L := measurableSet_le hs measurable_const
  have ht : MeasurableSet U := (measurableSet_le measurable_const hs).inter
    (measurableSet_le hs measurable_const)
  have hiu := hi.bdd_mul hu ⟨A, fun x => by rw [Real.norm_eq_abs]; exact hb x⟩
  have him : Integrable (fun x => max (u x) 0 * w x) ν :=
    hi.bdd_mul (hu.aemeasurable.max aemeasurable_const).aestronglyMeasurable
      ⟨A, fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (abs_le.mp (hb x)).2 hA⟩
  rw [← integral_const_mul, ← integral_indicator hl, ← integral_indicator ht,
    ← integral_const_mul, ← integral_add ((hi.indicator hl).const_mul A) (him.indicator ht)]
  apply integral_mono (hiu.const_mul _) (((hi.indicator hl).const_mul _).add (him.indicator ht))
  intro x
  simp only [Pi.add_apply]
  have hmx : 0 ≤ max (u x) 0 := le_max_right _ _
  have hle : c * (u x * w x) ≤ max (u x) 0 * w x :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x)) hc).trans
        (mul_le_of_le_one_left (mul_nonneg hmx (hw x)) hc')
  by_cases hx : x ∈ L
  · rw [Set.indicator_of_mem hx]
    apply le_add_of_le_of_nonneg
    · exact hle.trans (mul_le_mul_of_nonneg_right (max_le (abs_le.mp (hb x)).2 hA) (hw x))
    · exact Set.indicator_nonneg (fun y _ => mul_nonneg (le_max_right _ _) (hw y)) _
  · rw [Set.indicator_of_not_mem hx, mul_zero, zero_add]
    by_cases hy : x ∈ U
    · rwa [Set.indicator_of_mem hy]
    rw [Set.indicator_of_not_mem hy]
    have hr : r ≤ s x := le_of_not_ge fun hz => hy ⟨(lt_of_not_ge hx).le, hz⟩
    exact mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonpos_of_nonneg (hn x hr) (hw x))

theorem norm_sq_deconvolved (T S : ℝ) (G : Source n → Source d) (ξ : Source n) :
    let lam := 1 + (S ^ 2)⁻¹
    ‖deconvolved lam (field T G) ξ‖ ^ 2 = Real.exp (π * ‖ξ‖ ^ 2 / lam) *
      ‖𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ‖ ^ 2 := by
  intro lam
  rw [deconvolved, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp; ring

theorem norm_sq_rotated {lam : ℝ} (hl : 0 < lam) (ξ : Source n) :
    ‖-((1 / lam) • (ComplexStructure.canonical n).J ξ)‖ ^ 2 = ‖ξ‖ ^ 2 / lam ^ 2 := by
  rw [norm_neg, norm_smul, ComplexStructure.norm_J, Real.norm_of_nonneg (by positivity),
    mul_pow, div_pow, one_pow, one_div, div_eq_inv_mul]

theorem integrable_test {w : Source n → ℝ} (ha : HasNonnegativeFourier a)
    {R : ℝ} (hR : 0 < R) (lam : ℝ) (hi : Integrable w) :
    Integrable (fun ξ => (dilate a R hR (-((1 / lam) • (ComplexStructure.canonical n).J ξ))).re *
      w ξ) := by
  have h := (dilate a R hR).continuous
  have hj := (ComplexStructure.canonical n).J.continuous
  exact hi.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
    ⟨(a 0).re, fun ξ => by rw [Real.norm_eq_abs, dilate_apply]; exact abs_re_le_origin ha _⟩

/-- Split the total tested mass into a low-frequency cost and a shell term.
The input bound on the low frequencies does not require the test. -/
theorem split (ha : HasNonnegativeFourier a) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    {G : Source n → Source d} {T S R L : ℝ} (hR : 0 < R)
    (hD : Integrable (fun ξ => ‖deconvolved (1 + (S ^ 2)⁻¹) (field T G) ξ‖ ^ 2))
    (hL : let lam := 1 + (S ^ 2)⁻¹
          let B := {ξ : Source n | ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2 / 2}
          let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
          ((S ^ 2 / 2) ^ n)⁻¹ * (∫ ξ in B, Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2) ≤ L) :
    let lam := 1 + (S ^ 2)⁻¹
    let D := deconvolved lam (field T G)
    (lam ^ n)⁻¹ * ((S ^ 2 / 2) ^ n)⁻¹ *
      (∫ ξ, (dilate a R hR (-((1 / lam) • (ComplexStructure.canonical n).J ξ))).re * ‖D ξ‖ ^ 2) ≤
        (a 0).re * L + shell a T S R G := by
  intro lam D
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let z (ξ : Source n) := -((1 / lam) • (ComplexStructure.canonical n).J ξ)
  let B := {ξ : Source n | s ξ ≤ R ^ 2 / 2}
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let u (ξ : Source n) := (dilate a R hR (z ξ)).re
  let V := (S ^ 2 / 2) ^ n
  let w (ξ : Source n) := ‖D ξ‖ ^ 2
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  have hlam : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  have hl := zero_lt_one.trans_le hlam
  have he (ξ : Source n) : w ξ = Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2 :=
    norm_sq_deconvolved _ _ _ _
  have he' (ξ : Source n) : max (u ξ) 0 * w ξ =
      max (a (R⁻¹ • z ξ)).re 0 * Real.exp (π * lam * s ξ) * ‖b ξ‖ ^ 2 := by
    rw [he, show π * lam * s ξ = π * ‖ξ‖ ^ 2 / lam by unfold s; field_simp; ring, mul_assoc]
    rfl
  have hu : Continuous u := by
    have hj := (ComplexStructure.canonical n).J.continuous
    have hc := (dilate a R hR).continuous
    unfold u z
    fun_prop
  have hsign (ξ : Source n) (hξ : R ^ 2 ≤ s ξ) : u ξ ≤ 0 := by
    apply dilate_nonpos_outside haSign R hR
    rw [← sq_le_sq₀ hR.le (norm_nonneg _), norm_sq_rotated hl]
    exact hξ
  have hm : (lam ^ n)⁻¹ * (∫ ξ, u ξ * w ξ) ≤ (a 0).re * (∫ ξ in B, w ξ) +
      ∫ ξ in U, max (u ξ) 0 * w ξ :=
    majorize (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))
      (by unfold s; fun_prop) hu.aestronglyMeasurable hD (fun ξ => sq_nonneg _)
      (origin_nonneg ha) (fun ξ => abs_re_le_origin ha _) hsign
  rw [mul_comm ((lam ^ n)⁻¹), mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm (by unfold V; positivity : 0 ≤ V⁻¹)).trans ?_
  rw [mul_add, mul_left_comm V⁻¹ (a 0).re, funext he', funext he]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (origin_nonneg ha)) le_rfl

/-- Uniform upper estimate on the total tested integral for the window scales. -/
theorem upper [NeZero n] (ha : HasNonnegativeFourier a)
    (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) (p : ℕ) {C μ κ : ℝ}
    (hC : 0 ≤ C) (hμ : 0 < μ) (hκ : 0 < κ)
    (hr : π * μ / 2 < π / (32 * κ ^ 2)) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (G : Source n → Source d) (R : ℝ),
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-(π * μ / 2) * Q)) G → ∀ hR : 0 < R,
      R ^ 2 = μ * Q + t →
      let S := width κ Q
      let lam := 1 + (S ^ 2)⁻¹
      let D := deconvolved lam (field (Q ^ 2) G)
      (lam ^ n)⁻¹ * ((S ^ 2 / 2) ^ n)⁻¹ *
        (∫ ξ, (dilate a R hR (-((1 / lam) • (ComplexStructure.canonical n).J ξ))).re * ‖D ξ‖ ^ 2) ≤
          (a 0).re * (1 + (2 ^ n + 1) / (κ ^ 2 * Q ^ 3)) + shell a (Q ^ 2) S R G := by
  filter_upwards [negligible n p 0 C (by positivity : 0 < π * μ / 2) hκ hr,
    Chapter20LowFrequency.low_mass n p hC hμ hκ hr t] with Q h hl
  intro d G R hg hR hr'
  exact split ha haSign hR
    (Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
      (ComplexStructure.canonical n) (by positivity : 0 < 1 + (width κ Q ^ 2)⁻¹)
      (G := fun w j => G w j) (BargmannInput.integrable hg h.2.2.1) (sq_nonneg Q))
    (hl G R hg hr').2

end
end SedenionicHopf.ShellSplit
