import SedenionicHopf.LocalMetricPeak

/-!
# A local derivative bound from small scaled energy

A maximum of squared distance to the boundary times the trace supplies
the center for the peak estimate. If the trace at the original point
exceeds R⁻², the resulting peak contributes a fixed positive mass at
some scale at most R. This argument works without contractivity.
-/

namespace SedenionicHopf.MetricDoubling

open MeasureTheory Metric Set EuclideanWirtinger ProjectiveHolomorphic
  UniformProjectiveChart ProjectiveMetric ProjectiveCapacity LocalMetricPeak

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {x : Source n}

private theorem continuous_energy {s : Set (Source n)} (hf : ∀ z ∈ s, HasHolomorphicLiftAt f z) :
    ContinuousOn (energy f) s :=
  continuousOn_const.sub (fun z hz =>
    (analyticAt_projectiveDeficit (hf z hz)).continuousAt.continuousWithinAt)

private theorem weight_positive (n : ℕ) :
    0 < ∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2 := by
  have hc : Continuous (fun y : Source n => (1 - ‖y‖ ^ 2) ^ 2) := by fun_prop
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => sq_nonneg (1 - ‖y‖ ^ 2))
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))).mpr
  refine (measure_ball_pos volume (0 : Source n) zero_lt_one).trans_le (measure_mono ?_)
  intro y hy
  refine ⟨?_, ball_subset_closedBall hy⟩
  exact pow_ne_zero 2 (sub_pos.mpr (pow_lt_one₀ (norm_nonneg y)
    (mem_ball_zero_iff.mp hy) (by norm_num : 2 ≠ 0))).ne'

private theorem peak_point {L : ℝ} (hL : 1 ≤ L)
    (hf : ∀ z ∈ ball x 3, HasHolomorphicLiftAt f z)
    (h : L ^ 2 < (n : ℝ) * energy f x) :
    ∃ z ∈ closedBall x 1, ∃ D : ℝ, L ≤ D ∧ n * energy f z = D ^ 2 ∧
      (∀ y ∈ ball z (chartRadius / (2 * D)), HasHolomorphicLiftAt f y) ∧
      ∀ y ∈ ball z (chartRadius / (2 * D)), n * energy f y ≤ 4 * D ^ 2 := by
  let δ : Source n → ℝ := fun y => 1 - dist y x
  let e : Source n → ℝ := fun y => n * energy f y
  have he : ContinuousOn e (closedBall x 1) :=
    continuousOn_const.mul (continuous_energy fun z hz => hf z
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3) hz))
  have hc : ContinuousOn (fun y => δ y ^ 2 * e y) (closedBall x 1) := by
    have hδ : Continuous δ := by unfold δ; fun_prop
    exact (hδ.continuousOn.pow 2).mul he
  have hx := mem_closedBall_self (x := x) zero_le_one
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x 1).exists_isMaxOn ⟨_, hx⟩ hc
  let D := Real.sqrt (e z)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hsq : D ^ 2 = e z := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _))
  have hδ0 : 0 ≤ δ z := sub_nonneg.mpr (mem_closedBall.mp hz)
  have hδ1 : δ z ≤ 1 := sub_le_self _ dist_nonneg
  have hDx : L < δ z * D := by
    have hx' : δ x ^ 2 * e x ≤ δ z ^ 2 * e z := hmax hx
    have hlt : L ^ 2 < (δ z * D) ^ 2 := by
      rw [mul_pow, hsq]
      exact h.trans_le (by simpa only [show δ x = 1 by simp [δ], one_pow, one_mul] using hx')
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hδ0 hD) hlt
  have hLD := hDx.le.trans (mul_le_of_le_one_left hD hδ1)
  have hDp : 0 < D := zero_lt_one.trans_le (hL.trans hLD)
  have hδp : 0 < δ z := pos_of_mul_pos_left (zero_lt_one.trans (hL.trans_lt hDx)) hD
  have hr : chartRadius / (2 * D) ≤ δ z / 2 := by
    rw [div_le_iff₀ (show 0 < 2 * D from mul_pos (by norm_num) hDp)]
    rw [show δ z / 2 * (2 * D) = δ z * D by ring]
    exact radius_le_one.trans (hL.trans hDx.le)
  have hnear (y : Source n) (hy : y ∈ ball z (chartRadius / (2 * D))) :
      δ z / 2 ≤ δ y := by
    have hdist := (mem_ball.mp hy).le.trans hr
    unfold δ at hdist ⊢
    linarith only [hdist, dist_triangle y z x]
  have hsub (y : Source n) (hy : y ∈ ball z (chartRadius / (2 * D))) :
      y ∈ closedBall x 1 :=
    mem_closedBall.mpr (sub_nonneg.mp ((half_pos hδp).le.trans (hnear y hy)))
  refine ⟨z, hz, D, hLD, hsq.symm, fun y hy => hf y
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3) (hsub y hy)), ?_⟩
  intro y hy
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hδp))
  calc
    _ ≤ δ y ^ 2 * e y := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos hδp).le (hnear y hy) _) (mul_nonneg
        (Nat.cast_nonneg _) (energy_nonneg _ _))
    _ ≤ δ z ^ 2 * e z := hmax (hsub y hy)
    _ = _ := by rw [hsq]; ring

private theorem weighted_lower [NeZero n]
    (hf : ∀ z ∈ ball x 3, HasHolomorphicLiftAt f z)
    {z : Source n} (hz : z ∈ closedBall x 1)
    {t D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hpeak : ∀ h : Source n, ‖h‖ ≤ t → D ^ 2 / 2 ≤ n * energy f (z + h)) :
    (∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2) * (D ^ 2 / (2 * n)) ≤
      ∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2 * energy f (z + t • y) := by
  let s := closedBall (0 : Source n) 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsmul (y : Source n) (hy : y ∈ s) : ‖t • y‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hy)
  have hmap : MapsTo (fun y => z + t • y) s (ball x 3) := by
    intro y hy
    change dist (z + t • y) x < 3
    apply (dist_triangle _ z _).trans_lt
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [mem_closedBall.mp hz, hsmul y hy, ht1]
  have hce : ContinuousOn (fun y => energy f (z + t • y)) s :=
    (continuous_energy hf).comp (by fun_prop) hmap
  have hw : ContinuousOn (fun y : Source n => (1 - ‖y‖ ^ 2) ^ 2) s := by fun_prop
  rw [← integral_mul_const]
  refine setIntegral_mono_on
    ((hw.mul continuousOn_const).integrableOn_compact (isCompact_closedBall _ _))
    ((hw.mul hce).integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall ?_
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) * n)]
  linarith only [hpeak _ (hsmul y hy)]

/-- Small weighted scaled energy on all interior balls of radius up
to R bounds the intrinsic metric at the center. The threshold is fixed
before R and the target dimension. -/
theorem exists_bound (n : ℕ) [NeZero n] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ {d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {x : Source n},
        (∀ z ∈ ball x 3, HasHolomorphicLiftAt f z) →
        (∀ z ∈ closedBall x 1, ∀ t : ℝ, 0 < t → t ≤ R →
          t ^ 2 * (∫ y in closedBall (0 : Source n) 1,
            (1 - ‖y‖ ^ 2) ^ 2 * (1 - projectiveDeficit f (z + t • y))) ≤ ε) →
        ∀ u : Source n, projectiveDirectionalMetric f x u ≤ L ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨η, hη, hη1, hpeak⟩ := exists_radius n
  let W := ∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2
  have hW : 0 < W := weight_positive n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let ε : ℝ := η ^ 2 * W / (4 * n)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro R hR hR1
  have hL : 1 ≤ 1 / R := (le_div_iff₀ hR).mpr (by simpa using hR1)
  refine ⟨1 / R, hL, ?_⟩
  intro d f x hf hsmall u
  refine (directional_le_trace f x u).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  by_contra! h
  obtain ⟨z, hz, D, hLD, hD2, hh, hm⟩ := peak_point hL hf h
  have hD := hL.trans hLD
  have hDp := zero_lt_one.trans_le hD
  have ht := div_pos hη hDp
  have htR : η / D ≤ R := by
    rw [div_le_iff₀ hDp, mul_comm]
    exact hη1.trans ((div_le_iff₀ hR).mp hLD)
  have hb := weighted_lower hf hz ht (htR.trans hR1) (hpeak D hD hh hm hD2)
  have hbad : 2 * ε ≤ ε := by
    calc
      2 * ε = (η / D) ^ 2 * (W * (D ^ 2 / (2 * n))) := by
        dsimp [ε]
        field_simp
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (hsmall z hz _ ht htR)
  linarith only [hbad, hε]

end
end SedenionicHopf.MetricDoubling
