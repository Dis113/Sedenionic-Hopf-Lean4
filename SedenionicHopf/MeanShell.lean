import SedenionicHopf.ShellCost

/-!
# A lower bound for the weighted mass on the shell in Theorem 20.13

The test is Lipschitz and is nonpositive at the radial projection
of each rescaled frequency onto the unit sphere. The comparison
therefore works without assuming rotational symmetry.
-/

namespace SedenionicHopf.MeanShell

open Filter MeasureTheory FourierPositive EuclideanWirtinger BargmannInput
  BargmannLinearization GaussianCorrelationConsequences ShellScales ExponentialAbsorption WindowDecay
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {a : SchwartzMap (Source n) ℂ} {T S R K κ ε : ℝ}

/-- Unnormalized shell moment in the pairing argument. -/
def mass (T S R : ℝ) (G : Source n → Source d) : ℝ :=
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  ∫ ξ in U, (R ^ 2 - s ξ) * ‖deconvolved lam (field T G) ξ‖ ^ 2

/-- A first-order bound for the positive part on every nonzero ray. -/
theorem ray (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      max (a x).re 0 ≤ K * (1 - ‖x‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := (SchwartzMap.fderivCLM ℝ a).decay 0 0
  have hd (x) : ‖fderiv ℝ a x‖ ≤ C := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, SchwartzMap.fderivCLM_apply] using h x
  refine ⟨C,hC,fun x hx h1 => ?_⟩
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hx.ne']
  have hdist : ‖x - y‖ = 1 - ‖x‖ := by
    rw [show x - y = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (one_le_inv₀ hx |>.mpr h1)),
      neg_mul, sub_mul, one_mul, inv_mul_cancel₀ hx.ne', neg_sub]
  have hl : ‖a x - a y‖ ≤ C * ‖x - y‖ := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => a.differentiableAt) (fun z _ => hd z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [hdist] at hl
  have hr : (a x).re - (a y).re ≤ ‖a x - a y‖ := by
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hm := hsign y hy.ge
  apply le_trans (b := C * (1 - ‖x‖)) (max_le (by linarith)
    (mul_nonneg hC.le (sub_nonneg.mpr h1)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by nlinarith) _) hC.le

private theorem scaled (hK : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      max (a x).re 0 ≤ K * (1 - ‖x‖ ^ 2)) (hR : 0 < R)
    (ξ : Source n) (lam : ℝ) (hl : 0 < lam)
    (hξ : R ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / lam ^ 2 ∧ ‖ξ‖ ^ 2 / lam ^ 2 ≤ R ^ 2) :
    max (a (R⁻¹ • -((1 / lam) • (ComplexStructure.canonical n).J ξ))).re 0 ≤
      K / R ^ 2 * (R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2) := by
  let x := R⁻¹ • -((1 / lam) • (ComplexStructure.canonical n).J ξ)
  have hx : ‖x‖ ^ 2 = (‖ξ‖ ^ 2 / lam ^ 2) / R ^ 2 := by
    unfold x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      ShellSplit.norm_sq_rotated hl, div_eq_inv_mul _ (R ^ 2)]
  have hp : 0 < ‖x‖ := by
    have hpos : 0 < ‖x‖ ^ 2 := hx.symm ▸ div_pos (lt_of_lt_of_le (by positivity) hξ.1)
      (by positivity)
    exact pos_of_mul_pos_left (by rwa [← sq]) (norm_nonneg x)
  have hu : ‖x‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, hx, one_pow]
    exact (div_le_one (by positivity)).mpr hξ.2
  refine (hK x hp hu).trans_eq ?_
  rw [hx]
  field_simp
  ring

private theorem weighted {s u w : Source n → ℝ} {A : ℝ}
    (hc : Continuous s) (hs : ∀ ξ, 0 ≤ s ξ)
    (hu : Integrable (fun ξ => u ξ * w ξ)) (hw : Integrable w) (hp : ∀ ξ, 0 ≤ w ξ)
    (h : ∀ ξ, R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2 → u ξ ≤ A * (R ^ 2 - s ξ)) :
    let U := {ξ | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
    (∫ ξ in U, u ξ * w ξ) ≤ A * ∫ ξ in U, (R ^ 2 - s ξ) * w ξ := by
  intro U
  have hm : MeasurableSet U := (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)
  have hi : Integrable (fun ξ => max (R ^ 2 - s ξ) 0 * w ξ) :=
    hw.bdd_mul ((continuous_const.sub hc).max continuous_const).aestronglyMeasurable
      ⟨R ^ 2,fun ξ => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hs ξ)) (sq_nonneg _)⟩
  have hir : IntegrableOn (fun ξ => (R ^ 2 - s ξ) * w ξ) U := by
    apply hi.integrableOn.congr_fun _ hm
    intro ξ hξ
    simp only [max_eq_left (sub_nonneg.mpr hξ.2)]
  rw [← integral_const_mul]
  apply setIntegral_mono_on hu.integrableOn (hir.const_mul _) hm
  intro ξ hξ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ hξ) (hp ξ)

theorem compare (ha : HasNonnegativeFourier a)
    (hK : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 → max (a x).re 0 ≤ K * (1 - ‖x‖ ^ 2))
    {G : Source n → Source d} (hT : 0 < T) (S : ℝ) (hR : 0 < R)
    (hg : Good T ε G) (hε : ε ≤ 1) :
    ShellSplit.shell a T S R G ≤ ((S ^ 2 / 2) ^ n)⁻¹ * (K / R ^ 2 * mass T S R G) := by
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let z (ξ : Source n) := -((1 / lam) • (ComplexStructure.canonical n).J ξ)
  let u (ξ : Source n) := max (a (R⁻¹ • z ξ)).re 0
  let w (ξ : Source n) := ‖deconvolved lam (field T G) ξ‖ ^ 2
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  have hl : 0 < lam := by unfold lam; positivity
  have hi : Integrable w :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved
      (ComplexStructure.canonical n) hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε) hT.le
  have hu : Continuous u := by
    have hj := (ComplexStructure.canonical n).J.continuous
    have hc := a.continuous
    unfold u z
    fun_prop
  have hb (ξ : Source n) : ‖u ξ‖ ≤ (a 0).re := by
    unfold u
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (abs_le.mp (abs_re_le_origin ha _)).2 (origin_nonneg ha)
  have he (ξ : Source n) : u ξ * w ξ = u ξ * Real.exp (π * lam * s ξ) * ‖b ξ‖ ^ 2 := by
    have hd : w ξ = Real.exp (π * ‖ξ‖ ^ 2 / lam) * ‖b ξ‖ ^ 2 :=
      ShellSplit.norm_sq_deconvolved _ _ _ _
    rw [hd, show π * lam * s ξ = π * ‖ξ‖ ^ 2 / lam by unfold s; field_simp; ring, mul_assoc]
  have ht := weighted (s := s) (u := u) (R := R) (A := K / R ^ 2)
    (by unfold s; fun_prop) (fun _ => by unfold s; positivity)
    (hi.bdd_mul hu.aestronglyMeasurable ⟨_, hb⟩) hi (fun _ => sq_nonneg _)
    (fun ξ => scaled hK hR ξ lam hl)
  rw [funext he] at ht
  exact mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((S ^ 2 / 2) ^ n)⁻¹)

private theorem transfer {P V M L Q X : ℝ} (hP : 0 < P) (hK : 0 < K)
    (hV : 0 < V) (hR : 0 < R) (hQ : 0 < Q) (hl : 2 * L / P ≤ Q)
    (h : (P - L / Q) / R ^ 2 ≤ X) (hu : X ≤ V⁻¹ * (K / R ^ 2 * M)) :
    P / (2 * K) * V ≤ M := by
  have he : P / 2 ≤ P - L / Q := by
    have hh := (div_le_iff₀ hP).mp hl
    rw [le_sub_comm, show P - P / 2 = P / 2 by ring, div_le_iff₀ hQ]
    linarith
  have h' := (div_le_div_of_nonneg_right he (sq_nonneg R)).trans (h.trans hu)
  apply le_of_mul_le_mul_left _ (show 0 < K / R ^ 2 by positivity)
  rw [show K / R ^ 2 * (P / (2 * K) * V) = V * (P / 2 / R ^ 2) by field_simp; ring]
  exact (mul_le_mul_of_nonneg_left h' hV.le).trans_eq (mul_inv_cancel_left₀ hV.ne' _)

/-- The shell moment is bounded below by a fixed positive multiple of
the window volume at offset one. The constant is chosen before the
polynomial loss in the local lift. -/
theorem dimension [NeZero n] (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hκ : 0 < κ) (hr : FourierTestMargin.exponent a < π / (32 * κ ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → ∀ p : ℕ, ∀ᶠ d : ℕ in atTop,
      ∀ (G : Source n → Source d) (R : ℝ), let Q := dimensionScale n d
      Good (Q ^ 2) (C * Q ^ p * Real.exp (-FourierTestMargin.exponent a * Q)) G →
      0 < R → R ^ 2 = squaredLength a * Q + 1 →
      c * (width κ Q ^ 2 / 2) ^ n ≤ mass (Q ^ 2) (width κ Q) R G := by
  obtain ⟨K,hK,hk⟩ := ray hsign
  obtain ⟨L,_,h⟩ := ShellCost.dimension ha h0 har hsign hκ hr zero_le_one
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hP : 0 < (n : ℝ) * (a 0).re := mul_pos (by exact_mod_cast hn) (origin_pos ha h0)
  have ht := tendsto_dimensionScale n hn
  refine ⟨n * (a 0).re / (2 * K),by positivity,fun C hC p => ?_⟩
  filter_upwards [h C hC p, ht.eventually (eventually_ge_atTop (2 * L / (n * (a 0).re))),
    ht.eventually (small_errors n p C (FourierTestMargin.exponent_pos ha h0) hκ hr)]
    with d hd hl he
  intro G R Q hg hR hr'
  have hQ : 0 < Q := zero_lt_one.trans_le he.1
  have hS : 0 < width κ Q := zero_lt_one.trans_le he.2.1
  have hb := hd G R hg hR hr'
  rw [mul_one] at hb
  exact transfer hP hK (by positivity) hR hQ hl hb
    (compare ha hk (by positivity) (width κ Q) hR hg he.2.2.1)

end
end SedenionicHopf.MeanShell
