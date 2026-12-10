import SedenionicHopf.Chapter20WindowLift

/-!
# The global quadratic cost of Chapter 20

The infimum over centers comes before the lower limit in the radius.
No global bound on the metric is required. On each large ball we use
the averaging lemma with the indicator of the fixed smaller ball.
The boundary loss tends to zero uniformly in both the center and the map.
-/

namespace SedenionicHopf.QuadraticAverage

open Filter Metric MeasureTheory EuclideanWirtinger BallAverages
  ProjectiveHolomorphic MetricDiscrepancy Chapter20WindowLift ExponentialAbsorption
open scoped Topology ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {δ r T : ℝ}

/-- The quadratic root-mean-square error minimized over ball centers. -/
def minimalAverage (f : Source n → Projectivization ℂ (Source d)) (T : ℝ) : ℝ≥0∞ :=
  ⨅ c : Source n, ENNReal.ofReal
    (Real.sqrt ((∫ x in ball c T, hs f x ^ 2) / volume.real (ball c T)))

/-- Equation rms33, with the lower limit taken in the extended nonnegative
reals since individual entire maps may have unbounded mean error. -/
def cost (n d : ℕ) : ℝ≥0∞ :=
  ⨅ f : {f : Source n → Projectivization ℂ (Source d) // ∀ x, HasHolomorphicLiftAt f x},
    liminf (minimalAverage f.val) atTop

/-- For a nonempty projective target the infimum is finite. -/
theorem cost_lt_top (n d : ℕ) [NeZero d] : cost n d < ⊤ := by
  obtain ⟨v,hv⟩ := exists_ne (0 : Source d)
  let f : Source n → Projectivization ℂ (Source d) := fun _ => Projectivization.mk ℂ v hv
  have hf (x : Source n) : HasHolomorphicLiftAt f x :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ => v, differentiableOn_const v,
      fun _ _ => hv, fun _ _ => rfl⟩
  have hh (x : Source n) : hs f x = hs f 0 := by
    have h := translate_hs (c := x) (x := 0) (hf (x + 0))
    simpa only [f, add_zero] using h.symm
  have hlim : Tendsto (fun _ : ℝ => ENNReal.ofReal (hs f 0)) atTop
      (𝓝 (ENNReal.ofReal (hs f 0))) := tendsto_const_nhds
  refine lt_of_le_of_lt (iInf_le _ ⟨f,hf⟩) (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
    (r := hs f 0)))
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine le_trans (iInf_le _ (0 : Source n)) ?_
  simp_rw [hh]
  rw [setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _
    (volume_real_ball_pos (0 : Source n) hT).ne', Real.sqrt_sq (hs_nonneg _ _)]

private theorem local_integrable {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasHolomorphicLiftAt f x) (c : Source n) (T : ℝ) :
    IntegrableOn (fun x => hs f (c + x) ^ 2) (ball (0 : Source n) T) := by
  have hc : Continuous (hs f) :=
    continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => hf x))
  have hh : Continuous (fun x => hs f (c + x) ^ 2) :=
    (hc.comp (continuous_const.add continuous_id)).pow 2
  exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

private theorem lower_of_ratio {M : ℝ} (hr : 0 < r) (hT : r < T)
    (h : δ ≤ Real.sqrt ((T / (T - r)) ^ (2 * n) * M)) :
    δ * (1 - r / T) ^ n ≤ Real.sqrt M := by
  have hp := sub_pos.mpr hT
  have ht := hr.trans hT
  have he : 1 - r / T = (T - r) / T := by field_simp
  rw [he]
  rw [Real.sqrt_mul (by positivity), Nat.mul_comm 2,
    pow_mul, Real.sqrt_sq (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((T - r) / T) ^ n)).trans_eq ?_
  rw [mul_right_comm, ← mul_pow, div_mul_div_cancel₀ hp.ne', div_self ht.ne', one_pow, one_mul]

/-- A uniform lower bound for holomorphic maps on the radius-r ball
controls every translated larger ball with the exact boundary factor. -/
theorem finite_radius [NeZero n] (hr : 0 < r) (hT : r < T)
    (hloc : ∀ f : Source n → Projectivization ℂ (Source d),
      let U := ball (0 : Source n) r
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      δ ≤ Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U))
    {f : Source n → Projectivization ℂ (Source d)} (hf : ∀ x, HasHolomorphicLiftAt f x)
    (c : Source n) :
    δ * (1 - r / T) ^ n ≤ Real.sqrt ((∫ x in ball c T, hs f x ^ 2) / volume.real (ball c T)) := by
  let K := ballIndicator (V := Source n) r
  let H := fun x => hs f (c + x) ^ 2
  have hk (x : Source n) : K (-x) = K x := by simp [K, ballIndicator, Set.indicator, mem_ball]
  have hk₀ (x : Source n) : 0 ≤ K x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hk₁ (x : Source n) : K x ≤ 1 := by
    unfold K ballIndicator
    by_cases hx : x ∈ ball (0 : Source n) r <;> simp [hx]
  have hint : IntegrableOn H (ball 0 T) := local_integrable hf c T
  obtain ⟨a,_,_,hi,_,hw,_⟩ := WindowAveraging.exists_center hr hT le_rfl hk
    (integrable_ballIndicator r) hk₀ hk₁ hint (fun _ _ => sq_nonneg _)
  let g := fun y => f (c + a + y)
  have he (y : Source n) : hs g y ^ 2 = H (a + y) := by
    unfold H g
    rw [translate_hs (hf _), add_assoc]
  have hg : IntegrableOn (fun y => hs g y ^ 2) (ball (0 : Source n) r) := by
    simp_rw [he]
    exact hi
  have hh := hloc g (fun _ _ => translate_holomorphic (hf _)) hg
  dsimp only at hh
  simp_rw [he] at hh
  have hK : (∫ y in ball (0 : Source n) r, K y * H (a + y)) =
      ∫ y in ball (0 : Source n) r, H (a + y) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp [K, ballIndicator, hy]
  rw [hK, show (∫ y, K y) = volume.real (ball (0 : Source n) r) from integral_ballIndicator r]
    at hw
  rw [Measure.addHaar_real_ball_center volume c T,
    ← ProjectiveTranslation.integral_ball_translate (fun x => hs f x ^ 2)]
  apply lower_of_ratio hr hT
  refine hh.trans (Real.sqrt_le_sqrt ((div_le_iff₀ (volume_real_ball_pos _ hr)).mpr ?_))
  exact hw.trans_eq (mul_right_comm _ _ _)

/-- Taking the infimum over centers, the lower limit in T and then
the infimum over maps preserves a uniform one-radius lower bound. -/
theorem cost_lower [NeZero n] (hr : 0 < r)
    (hloc : ∀ f : Source n → Projectivization ℂ (Source d),
      let U := ball (0 : Source n) r
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      δ ≤ Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U)) :
    ENNReal.ofReal δ ≤ cost n d := by
  have hratio : Tendsto (fun T : ℝ => 1 - r / T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
  have hlim : Tendsto (fun T : ℝ => δ * (1 - r / T) ^ n) atTop (𝓝 δ) := by
    simpa using (hratio.pow n).const_mul δ
  apply le_iInf
  intro f
  rw [← (ENNReal.tendsto_ofReal hlim).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop r] with T hT
  exact le_iInf fun c => ENNReal.ofReal_le_ofReal (finite_radius hr hT hloc f.property c)

/-- The final averaging and dimension limit of Theorem 20.11.
The local estimate need only hold for maps on the indicated open
ball, with no contractivity or global integrability hypothesis. -/
theorem global_lower (n : ℕ) [NeZero n] (L F B : ℝ)
    (hloc : ∀ᶠ d : ℕ in atTop, ∀ f : Source n → Projectivization ℂ (Source d),
      let Q := dimensionScale n d
      let U := ball (0 : Source n) (Q ^ 3)
      (∀ z ∈ U, HasHolomorphicLiftAt f z) → IntegrableOn (fun x => hs f x ^ 2) U →
      (L - F / Q) * Q * Real.exp (-B * Q) ≤
        Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U)) :
    ENNReal.ofReal L ≤ liminf (fun d : ℕ =>
      let Q := dimensionScale n d
      cost n d / ENNReal.ofReal (Q * Real.exp (-B * Q))) atTop := by
  have hq := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht : Tendsto (fun d : ℕ => L - F / dimensionScale n d) atTop (𝓝 L) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hq).const_mul F)
  rw [← (ENNReal.tendsto_ofReal ht).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hloc, eventually_gt_atTop (0 : ℕ)] with d hlocal hd
  let Q := dimensionScale n d
  have hQ : 0 < Q := dimensionScale_pos n hd
  have hp : 0 < Q * Real.exp (-B * Q) := by positivity
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_ne_zero_iff.mpr hp))
    (.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul' hp.le, ← mul_assoc]
  exact cost_lower (pow_pos hQ 3) hlocal

end
end SedenionicHopf.QuadraticAverage
