import SedenionicHopf.Chapter20Localization
import SedenionicHopf.GaussianWindowFourier
import SedenionicHopf.ShellScales

/-!
# The Gaussian and linearization tails in equation windowder33

The Gaussian transform is uniformly small above the lower frequency
threshold. The L¹ part of linear33 bounds the remainder in the uniform
norm on frequency space. The polynomial losses for the weight and the
volume on the expanded annulus can both be absorbed at the same rate.
-/

namespace SedenionicHopf.WindowTail

open Filter MeasureTheory EuclideanWirtinger ExponentialAbsorption
  ControlledHolomorphicGauge GaussianCutoff BargmannInput BargmannLinearization
  GaussianWindowNorms WindowDecay Chapter20Localization
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {B κ μ t Q R : ℝ}

/-- Any fixed positive lower bound on ‖ξ‖²/Q gives arbitrary savings. -/
theorem gaussian_tail (n j : ℕ) (B : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) :
    ∀ᶠ Q : ℝ in atTop, ∀ ξ : Source n, μ * Q / 3 ≤ ‖ξ‖ ^ 2 →
      Q ^ j * ‖𝓕 (fun x : Source n => (W (width κ Q) x : ℂ)) ξ‖ ≤ Real.exp (-B * Q) := by
  have hg : Tendsto (fun Q : ℝ => width κ Q) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul_atTop hκ
  filter_upwards [eventually_ge_atTop (1 : ℝ), width_large hκ,
    hg.eventually (eventually_ge_atTop (3 * (B + 1) / (π * μ))),
    eventually_pow_mul_exp_le ((κ ^ 2) ^ n) (j + 3 * n) (lt_add_one B)]
    with Q hQ hS hs he
  intro ξ hξ
  have hq := zero_lt_one.trans_le hQ
  have hp := zero_lt_one.trans_le hS
  have ha : 3 * (B + 1) ≤ width κ Q ^ 2 * (π * μ) :=
    (div_le_iff₀ (by positivity : 0 < π * μ)).mp
      (hs.trans (le_self_pow₀ hS (by decide)))
  have hb : -π * width κ Q ^ 2 * ‖ξ‖ ^ 2 ≤ -(B + 1) * Q := by
    linarith only [mul_le_mul_of_nonneg_right ha hq.le,
      mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ π * width κ Q ^ 2)]
  rw [GaussianWindowFourier.fourier hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
    (by positivity : 0 ≤ (width κ Q ^ 2) ^ n)) (by positivity : 0 ≤ Q ^ j)).trans ?_
  apply le_trans (le_of_eq _) he
  rw [width_sq _ hq.le, mul_pow, pow_add, pow_mul]
  ring

private theorem fourier_diff {b u w e : Source n → ℂ} (hb : Integrable b)
    (hw : Integrable w) (he : Integrable e)
    (eq : ∀ x, u x = b x - (w x + e x)) (ξ : Source n) :
    𝓕 b ξ - 𝓕 u ξ = 𝓕 w ξ + 𝓕 e ξ := by
  have hi : Integrable (fun x => w x + e x) := hw.add he
  rw [funext eq, Real.fourierIntegral_eq, Real.fourierIntegral_eq,
    Real.fourierIntegral_eq, Real.fourierIntegral_eq]
  simp_rw [smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hb)
    ((Real.fourierIntegral_convergent_iff ξ).2 hi), sub_sub_cancel]
  simp_rw [smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hw)
    ((Real.fourierIntegral_convergent_iff ξ).2 he)

private theorem split {S ε : ℝ} {G : Source n → Source d} {j : ℕ}
    (hS : 0 < S) (hg : Good (Q ^ 2) ε G) (hε : ε ≤ 1)
    (hl : Linearized Q S B j G) :
    let T := Q ^ 2
    let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
    let u := 𝓕 (fun x => (↑(W S x * theta T x * potentialError G x) : ℂ))
    let w := 𝓕 (fun x : Source n => (W S x : ℂ))
    let e := 𝓕 (fun x => (remainder T S G x : ℂ))
    Continuous (fun ξ => b ξ - u ξ) ∧ ∀ ξ, b ξ - u ξ = w ξ + e ξ := by
  intro T b u w e
  have hb : Integrable (traceDensity T S G) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n)
      (by positivity : 0 < 1 + (S ^ 2)⁻¹) (G := fun w j => G w j)
      (BargmannInput.integrable hg hε)
  have hw : Integrable (W (n := n) S) := (gaussian (by positivity : 0 < S ^ 2)).1
  have he : Integrable (remainder T S G) := hl.2.1
  have eq (x : Source n) :
      (↑(W S x * theta T x * potentialError G x) : ℂ) =
        (traceDensity T S G x : ℂ) - ((W S x : ℂ) + (remainder T S G x : ℂ)) := by
    rw [remainder]
    push_cast
    ring
  have h (ξ : Source n) : b ξ - u ξ = w ξ + e ξ :=
    fourier_diff hb.ofReal hw.ofReal he.ofReal eq ξ
  refine ⟨?_,h⟩
  rw [funext h]
  have hw' : Continuous w := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hw.ofReal
  have he' : Continuous e := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner he.ofReal
  exact hw'.add he'

/-- Domination by a Gaussian of squared scale Q² avoids any estimate
of the volume of a sphere or the boundary of the annulus. -/
private theorem weighted {A : Set (Source n)} {j : ℕ} {E : ℝ} {f : Source n → ℂ}
    (hQ : 2 * Real.exp π ≤ Q) (hE : 0 ≤ E) (hA : MeasurableSet A) (hf : Continuous f)
    (h : ∀ ξ ∈ A, ‖ξ‖ ^ 2 ≤ Q ^ 2 ∧ Q ^ (j + n + 3) * ‖f ξ‖ ≤ 2 * E) :
    IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2) A ∧
      Real.sqrt (∫ ξ in A, ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2) ≤ (Q⁻¹) ^ j * E := by
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  let C := (Q⁻¹) ^ (j + n) * E
  let g (ξ : Source n) := Real.exp (-π * ‖ξ‖ ^ 2 / Q ^ 2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hle (ξ) (hξ : ξ ∈ A) : ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2 ≤ C ^ 2 * g ξ := by
    obtain ⟨hx,hh⟩ := h ξ hξ
    have h' : ‖ξ‖ ^ 2 * ‖f ξ‖ ≤ C * Real.exp (-π) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < Q ^ (j + n) * Q * Real.exp π)
      calc
        _ ≤ Q ^ (j + n) * Q * Real.exp π * (Q ^ 2 * ‖f ξ‖) := by gcongr
        _ = Q ^ (j + n + 3) * ‖f ξ‖ * Real.exp π := by rw [pow_add _ _ 3]; ring
        _ ≤ 2 * E * Real.exp π := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
        _ ≤ Q * E := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hQ hE
        _ = _ := by
          unfold C
          rw [inv_pow, Real.exp_neg]
          field_simp
          ring
    have hexp : Real.exp (-π) ^ 2 ≤ g ξ := by
      unfold g
      rw [← Real.exp_nat_mul, Real.exp_le_exp, le_div_iff₀ (by positivity : 0 < Q ^ 2)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le,
        mul_nonneg Real.pi_pos.le (sq_nonneg Q)]
    have hh' := pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow, mul_pow, ← pow_mul] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg C))
  obtain ⟨hi,hg⟩ : Integrable g ∧ (∫ ξ, g ξ) = (Q ^ 2) ^ n :=
    gaussian (show 0 < Q ^ 2 by positivity)
  have hc : Continuous (fun ξ => ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2) := by fun_prop
  have hdom := (hi.const_mul (C ^ 2)).integrableOn (s := A)
  have hi' : IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2) A := by
    refine hdom.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ 4 * ‖f ξ‖ ^ 2)]
    exact hle ξ hξ
  refine ⟨hi', Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  refine (setIntegral_mono_on hi' hdom hA hle).trans ?_
  refine (setIntegral_le_integral (hi.const_mul (C ^ 2))
    (Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans_eq ?_
  rw [integral_const_mul, hg, ← pow_mul, Nat.mul_comm 2, pow_mul]
  unfold C
  rw [pow_add, inv_pow, inv_pow]
  field_simp
  ring

theorem annular_bounds {S : ℝ} (hQ : 1 ≤ Q) (hS : 1 ≤ S)
    (hμ : 0 < μ) (ht : 0 ≤ t) (hR : R ^ 2 = μ * Q + t) (hq : 8 * (μ + t) ≤ Q)
    {ξ : Source n} (h₁ : R ^ 2 / 3 ≤ ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹) ^ 2)
    (h₂ : ‖ξ‖ ^ 2 / (1 + (S ^ 2)⁻¹) ^ 2 ≤ 2 * R ^ 2) :
    μ * Q / 3 ≤ ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ Q ^ 2 := by
  have hp := zero_lt_one.trans_le hQ
  have hs : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have hl : 1 ≤ 1 + (S ^ 2)⁻¹ := le_add_of_nonneg_right (by positivity)
  have hlu : 1 + (S ^ 2)⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hs]
  constructor
  · exact (by linarith : μ * Q / 3 ≤ R ^ 2 / 3).trans
      (h₁.trans (div_le_self (sq_nonneg _) (one_le_pow₀ hl)))
  · calc
      ‖ξ‖ ^ 2 ≤ 2 * R ^ 2 * (1 + (S ^ 2)⁻¹) ^ 2 := (div_le_iff₀ (by positivity)).mp h₂
      _ ≤ 2 * ((μ + t) * Q) * 2 ^ 2 := by
        have := ShellScales.radius_le hQ ht hR
        gcongr
      _ ≤ Q ^ 2 := by linarith only [mul_le_mul_of_nonneg_right hq hp.le]

private theorem remainder_bound {j : ℕ} {S : ℝ} {G : Source n → Source d}
    (hQ : 0 < Q) (hl : Linearized Q S B j G) (ξ : Source n) :
    Q ^ j * ‖𝓕 (fun x => (remainder (Q ^ 2) S G x : ℂ)) ξ‖ ≤ Real.exp (-B * Q) := by
  refine le_trans ?_ hl.2.2.2.1
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hQ.le _)
  apply (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- The exact trace transform can be replaced by that of the windowed
potential on the expanded annulus, even with the quadratic weight and
an arbitrary polynomial saving before window-volume normalization. -/
theorem negligible (n : ℕ) [NeZero n] (C : ℝ) (p j : ℕ)
    (hB : 0 < B) (hκ : 0 < κ) (hr : B < π / (32 * κ ^ 2))
    (hμ : 0 < μ) (ht : 0 ≤ t) :
    ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} (G : Source n → Source d) (R : ℝ),
      let T := Q ^ 2
      let S := width κ Q
      let lam := 1 + (S ^ 2)⁻¹
      let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
      let A := {ξ : Source n | R ^ 2 / 3 ≤ s ξ ∧ s ξ ≤ 2 * R ^ 2}
      let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
      let u := 𝓕 (fun x => (↑(W S x * theta T x * potentialError G x) : ℂ))
      Good T (C * Q ^ p * Real.exp (-B * Q)) G → R ^ 2 = μ * Q + t →
      IntegrableOn (fun ξ => ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) A ∧
      Real.sqrt (∫ ξ in A, ‖ξ‖ ^ 4 * ‖b ξ - u ξ‖ ^ 2) ≤ (Q⁻¹) ^ j * Real.exp (-B * Q) := by
  let k := j + n + 3
  filter_upwards [linear33 n C p k hB hκ hr, gaussian_tail n k B hκ hμ,
    eventually_ge_atTop (2 * Real.exp π), eventually_ge_atTop (8 * (μ + t))]
    with Q hl hw hq hq'
  intro d G R T S lam s A b u hg hR
  obtain ⟨hQ,hS,hε,hh⟩ := hl
  have hp := zero_lt_one.trans_le hQ
  have hlin := hh G hg
  obtain ⟨hc,he⟩ := split (zero_lt_one.trans_le hS) hg hε hlin
  have hm : Measurable s := by unfold s; fun_prop
  have hA : MeasurableSet A := (measurableSet_le measurable_const hm).inter
    (measurableSet_le hm measurable_const)
  refine weighted hq (Real.exp_pos _).le hA hc ?_
  intro ξ hξ
  obtain ⟨hlo,hhi⟩ := annular_bounds hQ hS hμ ht hR hq' hξ.1 hξ.2
  refine ⟨hhi, ?_⟩
  rw [he, two_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hp.le _)).trans ?_
  rw [mul_add]
  exact add_le_add (hw ξ hlo) (remainder_bound hp hlin ξ)

end
end SedenionicHopf.WindowTail
