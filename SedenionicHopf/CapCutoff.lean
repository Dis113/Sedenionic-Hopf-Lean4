import SedenionicHopf.Chapter20Restriction
import SedenionicHopf.RestrictPhysical
import SedenionicHopf.MeanRemainder

/-!
# Frequency cutoff error in the planar local cap estimate

The Gaussian convolution only sees the pure window near the selected
frequency, where the multiplier is one. Farther away, half of the
convolution exponent controls the error and the other half integrates
to the exact mass needed for the estimate.
-/

namespace SedenionicHopf.CapCutoff

open MeasureTheory Filter EuclideanWirtinger GaussianWindowNorms RestrictGaussian
  BargmannInput BargmannLinearization WindowDecay Chapter20Restriction FourierPositive
open scoped Real FourierTransform Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R l j T S ε : ℝ} {ξ η : Source 1} {d : ℕ} {G : Source 1 → Source d}

private theorem interior (hR : 40000 ≤ R^2) (hl : 1 ≤ l) (hl' : l ≤ 1.01)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) (hξ : ξ ∈ enlarged R l j) (hr : 0 < R) :
    0.68 * R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 1.05 * R := by
  have hp := zero_lt_one.trans_le hl
  have hlo : R^2/2 - 11 ≤ ‖ξ‖^2 / l^2 := by linarith only [hξ.2, hj']
  have hhi : ‖ξ‖^2 / l^2 ≤ R^2 + 10 := by linarith only [hξ.1, hj]
  have hd : R^2/2 - 11 ≤ ‖ξ‖^2 :=
    hlo.trans (div_le_self (sq_nonneg _) (one_le_pow₀ hl))
  have hu : ‖ξ‖^2 ≤ (R^2+10) * 1.01^2 :=
    ((div_le_iff₀ (by positivity : 0 < l^2)).mp hhi).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl' 2) (by positivity))
  exact ⟨le_of_sq_le_sq (by linarith only [hd,hR]) (norm_nonneg _),
    le_of_sq_le_sq (by linarith only [hu,hR]) (by positivity)⟩

private theorem plateau (hr : 0 < R) (hξ : 0.68 * R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 1.05 * R)
    (hd : ‖ξ - η‖ ≤ R/100) :
    MeanMultiplier.band (R⁻¹ • η) = 1 ∧ R^2/4 ≤ ‖η‖^2 := by
  have ⟨h₁,h₂⟩ := abs_le.mp (abs_norm_sub_norm_le ξ η)
  have hl : 0.65 * R ≤ ‖η‖ := by linarith only [hξ.1,h₂,hd,hr]
  have hu : ‖η‖ ≤ 1.1 * R := by linarith only [hξ.2,h₁,hd,hr]
  have hm : MeanCutoff.m (R⁻¹ • η) = 1 := by
    apply MeanCutoff.plateau <;>
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), inv_mul_eq_div]
    · exact (le_div_iff₀ hr).mpr hl
    · exact (div_le_iff₀ hr).mpr hu
  refine ⟨by rw [MeanMultiplier.band, hm, Complex.ofReal_one],?_⟩
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 0.65 * R) hl 2, sq_nonneg R]

private def trace (T S : ℝ) (G : Source 1 → Source d) (x : Source 1) : ℂ :=
  (traceDensity T S G x : ℂ)

private theorem trace_bound (hS : 0 < S) (hg : Good T ε G) (hε : ε ≤ 1) :
    Integrable (trace T S G) ∧ ∀ η, ‖𝓕 (trace T S G) η‖ ≤ 16 * S^2 := by
  have hG := BargmannInput.integrable hg hε
  have hb : ∀ᵐ w ∂BargmannLift.ballMeasure (V := Source 1) T, weightedNorm G w ≤ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact weighted_le hg hε hw
  have hh := BargmannLift.window_density_integral_le (ComplexStructure.canonical 1) 1
    (BargmannInput.dim 1) (G := fun w j => G w j) hG (by norm_num : (0 : ℝ) ≤ 2) hb hS
  have hi : Integrable (traceDensity T S G) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical 1)
      (by positivity : 0 < 1 + (S^2)⁻¹) (G := fun w j => G w j) hG
  refine ⟨hi.ofReal,fun η => (norm_transform_le volume (trace T S G) η).trans ?_⟩
  have he : ∀ x, ‖trace T S G x‖ = traceDensity T S G x := by
    intro x
    rw [trace,Complex.norm_real, traceDensity, Real.norm_of_nonneg
      (GaussianCorrelationConsequences.density_nonneg _ _ _)]
  simp_rw [he]
  exact hh.trans_eq (by ring)

private theorem window (hS : 0 < S) (η : Source 1) :
    ‖𝓕 (fun x : Source 1 => (W S x : ℂ)) η‖ = S^2 * Real.exp (-π * S^2 * ‖η‖^2) := by
  rw [GaussianWindowFourier.fourier hS, pow_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem subtract {f g : Source 1 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (a : ℂ) (ξ : Source 1) :
    𝓕 (fun x => f x - a * g x) ξ = 𝓕 f ξ - a * 𝓕 g ξ := by
  rw [Real.fourierIntegral_eq]
  simp_rw [smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 (hg.const_mul a))]
  congr 1
  rw [Real.fourierIntegral_eq, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Circle.smul_def, smul_eq_mul,
    Circle.smul_def, smul_eq_mul, mul_left_comm])

private def radiusWeight (R : ℝ) (v : Source 1) : ℝ :=
  Real.exp (-π * ‖v‖^2 / (2/R^2))

private def size (R S : ℝ) : ℝ := R^2 * (33 * S^2 * Real.exp (-(2*π*R^2)))

private theorem pointwise (hr : 0 < R) (hR : 40000 ≤ R^2) (hs : 100 ≤ S^2)
    (hξ : 0.68 * R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 1.05 * R)
    {b w : ℂ} (hb : ‖b‖ ≤ 16 * S^2)
    (hw : ‖w‖ = S^2 * Real.exp (-π * S^2 * ‖η‖^2)) :
    ‖(↑(R^2) : ℂ) * (MeanMultiplier.band (R⁻¹ • η) * (b - w)) - ↑(R^2) * b‖ *
      radiusWeight R (ξ - η) ≤ size R S := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hp : 0 ≤ radiusWeight R (ξ-η) := (Real.exp_pos _).le
  by_cases hd : ‖ξ - η‖ ≤ R/100
  · obtain ⟨hm,he⟩ := plateau hr hξ hd
    rw [hm, one_mul, sub_right_comm, sub_self, zero_sub, norm_neg, hw]
    have hm' : radiusWeight R (ξ-η) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
        (by positivity))
    refine (mul_le_of_le_one_right (by positivity) hm').trans ?_
    have h₁ : 2 * R^2 ≤ S^2 * ‖η‖^2 := by
      linarith only [mul_le_mul hs he (by positivity) (sq_nonneg _), sq_nonneg R]
    refine mul_le_mul (by linarith [sq_nonneg S]) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
  · have hm : ‖MeanMultiplier.band (R⁻¹ • η)‖ ≤ 1 := by
      rw [MeanMultiplier.band, Complex.norm_real, Real.norm_of_nonneg (MeanCutoff.nonneg _)]
      exact MeanCutoff.le_one _
    have hw' : ‖w‖ ≤ S^2 := by
      rw [hw]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by
        rw [neg_mul, neg_mul]
        exact neg_nonpos.mpr (by positivity)))
    refine mul_le_mul ?_ ?_ hp (by positivity)
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hm) le_rfl).trans ?_
      linarith only [hb,hw',norm_sub_le b w]
    · unfold radiusWeight
      rw [Real.exp_le_exp, div_div_eq_mul_div]
      have h₁ : 4 ≤ ‖ξ - η‖^2 := by
        linarith only [hR,pow_le_pow_left₀ (by positivity : 0 ≤ R / 100) (le_of_not_ge hd) 2]
      linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ π * R^2)]

private theorem smoothed {f : Source 1 → ℂ} {A : ℝ} (hr : 0 < R)
    (hf : Integrable f) (hb : ∀ η, ‖𝓕 f η‖ * radiusWeight R (ξ-η) ≤ A) (y : Source 1) :
    ‖𝓕 (localize R f y) ξ‖ ≤ 2*A := by
  have hs : 0 < 2/R^2 := by positivity
  have hi : Integrable (radiusWeight R) := (gaussian hs).1
  have hm : (∫ v : Source 1, radiusWeight R v) = 2/R^2 :=
    (gaussian hs).2.trans (pow_one _)
  rw [RestrictPhysical.spectrum hr hf,convolution_mul]
  refine le_trans (norm_integral_le_of_norm_le
    ((hi.comp_sub_left ξ).const_mul (A * R^2)) ?_) ?_
  · filter_upwards with η
    have he : Real.exp (-π * R^2 * ‖ξ-η‖^2) = radiusWeight R (ξ-η) * radiusWeight R (ξ-η) := by
      unfold radiusWeight
      rw [← Real.exp_add,div_div_eq_mul_div]
      congr 1
      ring
    rw [norm_mul,norm_mul,norm_phase,one_mul,window hr,he]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb η) (sq_nonneg R)) ((Real.exp_pos _).le : 0 ≤ radiusWeight R (ξ-η)))
    ring
  · rw [integral_const_mul, integral_sub_left_eq_self (radiusWeight R) volume ξ, hm]
    apply le_of_eq
    field_simp
    ring

private theorem difference {b Φ : Source 1 → ℂ} (hb : Integrable b) (hf : Integrable Φ)
    (y ξ : Source 1) (R : ℝ) :
    𝓕 (localize R Φ y) ξ - (↑(R^2) : ℂ) * 𝓕 (localize R b y) ξ =
      𝓕 (localize R (fun x => Φ x - (↑(R^2) : ℂ) * b x) y) ξ := by
  rw [← subtract (RestrictPhysical.integrable R hf y) (RestrictPhysical.integrable R hb y)]
  congr 2
  funext x
  unfold localize
  ring

private theorem absorb (h : 66*S^2 * Real.exp (-π*R^2) ≤ 1) (hl : 1 ≤ l)
    (hl' : l ≤ 1.01) (hj : 0 ≤ j) :
    (2 * size R S)^2 ≤ R^4 * Real.exp (-π*l*(R^2-j)) := by
  have ha : 2 * size R S ≤ R^2 * Real.exp (-π*R^2) := by
    calc
      _ = (66*S^2 * Real.exp (-π*R^2)) * (R^2 * Real.exp (-π*R^2)) := by
        unfold size
        rw [show -(2*π*R^2) = -π*R^2 + -π*R^2 by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h
  have hb : l * (R^2-j) ≤ 2 * R^2 := by
    linarith only [mul_nonneg (zero_le_one.trans hl) hj,
      mul_le_mul_of_nonneg_right hl' (sq_nonneg R), sq_nonneg R]
  refine (pow_le_pow_left₀ (by unfold size; positivity) ha 2).trans ?_
  rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ R^4 by positivity)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

variable {B κ μ : ℝ}

private theorem scales (hκ : 0 < κ) (hμ : 0 < μ) :
    ∀ᶠ Q : ℝ in atTop, let S := width κ Q
      let R := Real.sqrt (μ*Q+1)
      0 < R ∧ 40000 ≤ R^2 ∧ 0 < S ∧ 100 ≤ S^2 ∧
        1 + (S^2)⁻¹ ≤ 1.01 ∧ 66*S^2 * Real.exp (-π*R^2) ≤ 1 := by
  have hx := ExponentialAbsorption.eventually_pow_mul_exp_le (66*κ^2) 3
    (by positivity : 0 < π*μ)
  filter_upwards [hx,eventually_ge_atTop (40000 / μ),
    eventually_ge_atTop (0 : ℝ), (tendsto_rpow_atTop (show (0:ℝ) < 3/2 by norm_num)).const_mul_atTop
    hκ |>.eventually (eventually_ge_atTop (10 : ℝ))] with Q he hq hp hs
  intro S R
  have hR : R^2 = μ*Q + 1 := Real.sq_sqrt (by positivity)
  have h₁ : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) hs
  have h₂ : 100 ≤ S^2 := (show (100:ℝ) ≤ 10^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hs 2)
  refine ⟨by unfold R; positivity,by linarith [(div_le_iff₀ hμ).mp hq], h₁,h₂,?_,?_⟩
  · linarith [(inv_le_inv₀ (pow_pos h₁ 2) (by norm_num : (0:ℝ) < 100)).mpr h₂]
  · simp only [neg_zero,zero_mul,Real.exp_zero] at he
    rw [hR,show S^2 = κ^2 * Q^3 from width_sq κ hp,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Real.pi_pos]))
      (by positivity)).trans he

/-- Replacing the localized cutoff witness by the localized trace incurs a
uniform exponentially small error on all enlarged annuli. -/
theorem error (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source 1 → Source d}
      {Φ : Source 1 → ℂ},
      let S := width κ Q
      let R := Real.sqrt (μ*Q+1)
      let l := 1 + (S^2)⁻¹
      let b := fun x => (traceDensity (Q^2) S G x : ℂ)
      Good (Q^2) (C*Q^14*Real.exp (-B*Q)) G → Integrable Φ →
        𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∀ i : ℕ, (i : ℝ) ≤ R^2/2 → ∀ y ξ, ξ ∈ enlarged R l i →
        ‖𝓕 (localize R Φ y) ξ - (↑(R^2) : ℂ) * 𝓕 (localize R b y) ξ‖^2 ≤
          K * R^4 * Real.exp (-π*l*(R^2-i)) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [scales hκ hμ, ExponentialAbsorption.eventually_pow_mul_exp_le C 14 hB]
    with Q h hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G Φ S R l b hg hf he i hi y ξ hξ
  obtain ⟨hr,hR,hS,hs,hl',ha⟩ := h
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  obtain ⟨hb,hbn⟩ := trace_bound (S := S) hS hg hε
  have hband := interior hR hl hl' (Nat.cast_nonneg i) hi hξ hr
  have hb' : Integrable b := hb
  rw [one_mul,difference hb' hf]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
    (smoothed (A := size R S) hr (hf.sub (hb'.const_mul (↑(R^2) : ℂ))) ?_ y) 2)
    (absorb ha hl hl' (Nat.cast_nonneg i))
  intro η
  change ‖𝓕 (fun x => Φ x - (↑(R^2) : ℂ) * b x) η‖ * radiusWeight R (ξ-η) ≤ size R S
  rw [subtract hf hb',he,MeanRemainder.spectrum]
  exact pointwise hr hR hs hband (hbn η) (window hS η)

end
end SedenionicHopf.CapCutoff
