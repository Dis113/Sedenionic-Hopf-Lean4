import SedenionicHopf.BargmannInput

/-!
# Local Schur estimate for a continuous family of vectors

We estimate the frame operator on a ball directly from the absolute
row integrals of the Gram kernel. This works in every target dimension.
-/

namespace SedenionicHopf.PatchSchur

open MeasureTheory Metric EuclideanWirtinger
open scoped InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

/-- The frame operator of a family integrated over a patch. -/
def frame (u : Source n → Source d) (s : Set (Source n)) : Source d →L[ℂ] Source d :=
  ∫ x in s, (innerSL ℂ (u x)).smulRight (u x)

private theorem onBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Source n → E} (hf : Continuous f) (z : Source n) (r : ℝ) :
    IntegrableOn f (ball z r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

theorem inner_frame (u : Source n → Source d) (hu : Continuous u)
    (z : Source n) (r : ℝ) (v w : Source d) :
    ⟪v, frame u (ball z r) w⟫_ℂ =
      ∫ x in ball z r, ⟪u x, w⟫_ℂ * ⟪v, u x⟫_ℂ := by
  have hc : Continuous (fun x => (innerSL ℂ (u x)).smulRight (u x)) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := Source d) (F := Source d)).continuous.comp
      (((innerSL ℂ).continuous.comp hu).prodMk hu)
  rw [frame, ContinuousLinearMap.integral_apply (onBall hc z r)]
  change ⟪v, ∫ x in ball z r, ⟪u x, w⟫_ℂ • u x⟫_ℂ = _
  rw [← integral_inner (onBall ((hu.inner continuous_const).smul hu) z r)]
  simp only [inner_smul_right]

theorem diag_frame (u : Source n → Source d) (hu : Continuous u)
    (z : Source n) (r : ℝ) (v : Source d) :
    ‖⟪v, frame u (ball z r) v⟫_ℂ‖ = ∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ ^ 2 := by
  rw [inner_frame u hu, ← Real.norm_of_nonneg (integral_nonneg
    (fun x => sq_nonneg ‖⟪u x, v⟫_ℂ‖) : (0 : ℝ) ≤ ∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ ^ 2),
    ← Complex.norm_real, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← inner_conj_symm (𝕜 := ℂ) v (u x), Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem cross (u : Source n → Source d) (hu : Continuous u)
    (z : Source n) (r : ℝ) (v w : Source d) :
    ‖⟪v, frame u (ball z r) w⟫_ℂ‖ ≤
      ∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ * ‖⟪u x, w⟫_ℂ‖ := by
  rw [inner_frame u hu]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul, norm_inner_symm v, mul_comm]

private theorem rows (z : Source n) {r A : ℝ}
    (k : Source n → Source n → ℝ) (hk : Continuous (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hs : ∀ x y, k x y = k y x)
    (h : ∀ x ∈ ball z r, (∫ y in ball z r, k x y) ≤ A)
    (f g : Source n → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hgk : ∀ x, g x ≤ ∫ y in ball z r, k x y * f y) :
    (∫ x in ball z r, g x * f x) ≤ A * ∫ x in ball z r, f x ^ 2 := by
  let s := ball z r
  let b := fun x y => k x y * f x ^ 2
  have hb : Integrable (Function.uncurry b) ((volume.restrict s).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    have hbc : Continuous (Function.uncurry b) := hk.mul ((hf.comp continuous_fst).pow 2)
    exact (hbc.continuousOn.integrableOn_compact
      ((isCompact_closedBall z r).prod (isCompact_closedBall z r))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hrow : (∫ x in s, ∫ y in s, b x y) ≤ A * ∫ x in s, f x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hb.integral_prod_left
      (onBall (continuous_const.mul (hf.pow 2)) z r) measurableSet_ball ?_
    intro x hx
    change (∫ y in s, k x y * f x ^ 2) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)
  have hl : IntegrableOn (fun x => ∫ y in s, b x y) s := hb.integral_prod_left
  have hr : IntegrableOn (fun x => ∫ y in s, b y x) s := hb.integral_prod_right
  have hp : 2 * (∫ x in s, g x * f x) ≤
      (∫ x in s, ∫ y in s, b x y) + ∫ x in s, ∫ y in s, b y x := by
    rw [← integral_const_mul, ← integral_add hl hr]
    refine setIntegral_mono_on (onBall (continuous_const.mul (hg.mul hf)) z r)
      (hl.add hr) measurableSet_ball ?_
    intro x _
    have hx : Continuous (k x) := hk.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hy : Continuous (fun y => k y x) := hk.comp (continuous_id.prodMk (continuous_const (y := x)))
    have hi : IntegrableOn (b x) s := onBall (hx.mul continuous_const) z r
    have hj : IntegrableOn (fun y => b y x) s := onBall (hy.mul (hf.pow 2)) z r
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hgk x) (hf0 x)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    change 2 * ((∫ y in s, k x y * f y) * f x) ≤ (∫ y in s, b x y) + ∫ y in s, b y x
    rw [← integral_mul_const, ← integral_const_mul, ← integral_add hi hj]
    refine setIntegral_mono_on (onBall (continuous_const.mul
      ((hx.mul hf).mul continuous_const)) z r) (hi.add hj) measurableSet_ball ?_
    intro y _
    change 2 * (k x y * f y * f x) ≤ k x y * f x ^ 2 + k y x * f y ^ 2
    rw [hs y x]
    nlinarith only [mul_nonneg (hk0 x y) (sq_nonneg (f x - f y))]
  rw [← integral_integral_swap hb] at hp
  change (∫ x in s, g x * f x) ≤ A * ∫ x in s, f x ^ 2
  linarith only [hrow, hp]

private theorem sq_cross (u : Source n → Source d) (hu : Continuous u)
    (z : Source n) (r : ℝ) (v : Source d) :
    ‖frame u (ball z r) v‖ ^ 2 ≤
      ∫ x in ball z r, ‖⟪u x, frame u (ball z r) v⟫_ℂ‖ * ‖⟪u x, v⟫_ℂ‖ := by
  have he := cross u hu z r (frame u (ball z r) v) v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at he
  exact he

/-- A uniform bound on the absolute rows of the Gram kernel gives the
same upper bound for the frame energy. -/
theorem bound (u : Source n → Source d) (hu : Continuous u) (z : Source n)
    {r A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ ball z r, (∫ y in ball z r, ‖⟪u x, u y⟫_ℂ‖) ≤ A) (v : Source d) :
    (∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ ^ 2) ≤ A * ‖v‖ ^ 2 := by
  let a := frame u (ball z r) v
  have ha : ‖a‖ ^ 2 ≤ A * ∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ ^ 2 := by
    refine (sq_cross u hu z r v).trans (rows z (fun x y => ‖⟪u x, u y⟫_ℂ‖)
      ?_ (fun _ _ => norm_nonneg _) (fun _ _ => norm_inner_symm _ _) h
      (fun x => ‖⟪u x, v⟫_ℂ‖) (fun x => ‖⟪u x, a⟫_ℂ‖)
      (hu.inner continuous_const).norm (hu.inner continuous_const).norm
      (fun _ => norm_nonneg _) ?_)
    · exact ((hu.comp continuous_fst).inner (hu.comp continuous_snd)).norm
    · intro x
      refine (cross u hu z r (u x) v).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with y
      rw [norm_inner_symm (u y) (u x)]
  rw [← diag_frame u hu z r v] at ha ⊢
  change ‖⟪v, a⟫_ℂ‖ ≤ _
  by_cases hv : ‖⟪v, a⟫_ℂ‖ = 0
  · rw [hv]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
  calc
    _ = ‖⟪v, a⟫_ℂ‖ ^ 2 := (sq _).symm
    _ ≤ (‖v‖ * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ = ‖v‖ ^ 2 * ‖a‖ ^ 2 := mul_pow _ _ _
    _ ≤ ‖v‖ ^ 2 * (A * ‖⟪v, a⟫_ℂ‖) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = _ := by ring

/-- The frame energy bound controls the operator norm with no loss. -/
theorem norm_le (u : Source n → Source d) (hu : Continuous u) (z : Source n)
    (r : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v, (∫ x in ball z r, ‖⟪u x, v⟫_ℂ‖ ^ 2) ≤ A * ‖v‖ ^ 2) :
    ‖frame u (ball z r)‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_bound _ hA ?_
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let a := frame u (ball z r) v
  change ‖a‖ ≤ _
  by_cases ha : a = 0
  · rw [ha, norm_zero]
    positivity
  let f := fun x => ‖⟪u x, v⟫_ℂ‖
  let g := fun x => ‖⟪u x, a⟫_ℂ‖
  have hf : Continuous f := (hu.inner continuous_const).norm
  have hg : Continuous g := (hu.inner continuous_const).norm
  have hv0 := norm_pos_iff.mpr hv
  have ha0 := norm_pos_iff.mpr ha
  have hi : IntegrableOn (fun x => ‖v‖ ^ 2 * g x ^ 2) (ball z r) :=
    onBall (continuous_const.mul (hg.pow 2)) z r
  have hj : IntegrableOn (fun x => ‖a‖ ^ 2 * f x ^ 2) (ball z r) :=
    onBall (continuous_const.mul (hf.pow 2)) z r
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * ‖v‖ * ‖a‖ ^ 2)
  calc
    _ = 2 * ‖v‖ * ‖a‖ * ‖a‖ ^ 2 := by ring
    _ ≤ 2 * ‖v‖ * ‖a‖ * ∫ x in ball z r, g x * f x :=
      mul_le_mul_of_nonneg_left (sq_cross u hu z r v) (by positivity)
    _ ≤ ‖v‖ ^ 2 * (∫ x in ball z r, g x ^ 2) + ‖a‖ ^ 2 * ∫ x in ball z r, f x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
      apply setIntegral_mono_on (onBall (continuous_const.mul (hg.mul hf)) z r)
        (hi.add hj) measurableSet_ball
      intro x _
      change 2 * ‖v‖ * ‖a‖ * (g x * f x) ≤ ‖v‖ ^ 2 * g x ^ 2 + ‖a‖ ^ 2 * f x ^ 2
      nlinarith only [sq_nonneg (‖v‖ * g x - ‖a‖ * f x)]
    _ ≤ ‖v‖ ^ 2 * (A * ‖a‖ ^ 2) + ‖a‖ ^ 2 * (A * ‖v‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (h a) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (h v) (sq_nonneg _))
    _ = _ := by ring

end

end SedenionicHopf.PatchSchur
