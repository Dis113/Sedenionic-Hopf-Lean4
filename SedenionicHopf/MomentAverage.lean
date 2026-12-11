import SedenionicHopf.MomentCost
import SedenionicHopf.MomentPower

/-!
# From a fixed disk to the planar Lᵖ error of Corollary 20.20

The normalized extended norm of the intrinsic discrepancy equals the
ordinary p-mean of the absolute scalar deficit. Averaging over centers
gives an explicit boundary factor independent of the entire map. This
allows minimization over the centers before the lower limit in radius.
-/

namespace SedenionicHopf.MomentAverage

open Filter Metric MeasureTheory EuclideanWirtinger BallAverages
  ProjectiveHolomorphic ProjectiveMetric MetricDiscrepancy ProjectiveTranslation
  Chapter20WindowLift GaussianWindowCenter MomentNorm
open scoped Topology ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {d : ℕ} {p r δ T : ℝ} {f : E → Projectivization ℂ (Source d)}

theorem integrable (hp : 0 < p) (hf : ∀ x, HasHolomorphicLiftAt f x) (c : E) (T : ℝ) :
    IntegrableOn (fun x => |projectiveDeficit f x| ^ p) (ball c T) := by
  have hc : Continuous (hs f) :=
    continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => hf x))
  have h : Continuous (fun x => |projectiveDeficit f x| ^ p) := by
    simp_rw [← LocalMetricInput.hs_one (hf _)]
    exact (Real.continuous_rpow_const hp.le).comp hc
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall c T)).mono_set
    ball_subset_closedBall

/-- The probability normalization agrees with the scalar p-mean on
every translated disk. Only integrability on compact sets is used. -/
theorem local_eq (hp : 0 < p) (hf : ∀ x, HasHolomorphicLiftAt f x) (c : E) :
    localError (ENNReal.ofReal p) f c T =
      ENNReal.ofReal (pMean (fun z => |projectiveDeficit f (c + z)|) p T) := by
  by_cases hT : 0 < T
  · have hn (x) : 0 ≤ |projectiveDeficit f x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have h0 : 0 ≤ (∫ x in ball c T, |projectiveDeficit f x| ^ p) / volume.real (ball c T) :=
      div_nonneg (integral_nonneg hn) measureReal_nonneg
    rw [pMean, integral_ball_translate (fun x => |projectiveDeficit f x| ^ p),
      ← Measure.addHaar_real_ball_center volume c T,
      ← ENNReal.ofReal_rpow_of_nonneg h0 (inv_nonneg.mpr hp.le),
      ENNReal.ofReal_div_of_pos (volume_real_ball_pos c hT),
      ofReal_integral_eq_lintegral_ofReal (integrable hp hf c T) (Eventually.of_forall hn),
      measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [localError, disk, eLpNorm_eq_lintegral_rpow_enorm
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, one_div, lintegral_smul_measure, smul_eq_mul,
      mul_comm, ← div_eq_mul_inv]
    simp only [Real.enorm_eq_ofReal_abs, LocalMetricInput.hs_one (hf _),
      abs_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  · simp [localError, disk, pMean, ball_eq_empty.mpr (not_lt.mp hT),
      Real.zero_rpow (inv_ne_zero hp.ne')]

private theorem lower_of_ratio {M : ℝ} (hr : 0 < r) (hT : r < T) (hm : 0 ≤ M)
    (h : δ ≤ ((T / (T - r)) ^ 2 * M) ^ p⁻¹) :
    δ * ((1 - r / T) ^ 2) ^ p⁻¹ ≤ M ^ p⁻¹ := by
  have h0 := sub_pos.mpr hT
  have ht := hr.trans hT
  rw [show 1 - r / T = (T - r) / T by field_simp]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq ?_
  rw [← Real.mul_rpow (mul_nonneg (sq_nonneg _) hm) (sq_nonneg _), mul_right_comm,
    ← mul_pow, div_mul_div_cancel₀ h0.ne', div_self ht.ne', one_pow, one_mul]

set_option maxHeartbeats 500000 in
/-- The exact boundary correction in the plane, for any positive exponent. -/
theorem finite_radius (hp : 0 < p) (hr : 0 < r) (hT : r < T)
    (hl : ∀ g : E → Projectivization ℂ (Source d), (∀ x, HasHolomorphicLiftAt g x) →
      δ ≤ pMean (fun z => |projectiveDeficit g z|) p r)
    (hf : ∀ x, HasHolomorphicLiftAt f x) (c : E) :
    ENNReal.ofReal (δ * ((1 - r / T) ^ 2) ^ p⁻¹) ≤
      localError (ENNReal.ofReal p) f c T := by
  let K := ballIndicator (V := E) r
  let H := fun x => |projectiveDeficit f (c + x)| ^ p
  have hk (x : E) : K (-x) = K x := by simp [K, ballIndicator, Set.indicator, mem_ball]
  have hk₀ (x : E) : 0 ≤ K x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hk₁ (x : E) : K x ≤ 1 := by
    unfold K ballIndicator
    by_cases hx : x ∈ ball (0 : E) r <;> simp [hx]
  have hn (x) : 0 ≤ H x := Real.rpow_nonneg (abs_nonneg _) _
  have hint : IntegrableOn H (ball 0 T) := by
    have hi := integrable hp (f := fun z => f (c + z))
      (fun z => translate_holomorphic (hf _)) 0 T
    simpa only [translate_deficit] using hi
  obtain ⟨a,_,_,_,_,hw,_⟩ := WindowAveraging.exists_center hr hT le_rfl hk
    (integrable_ballIndicator r) hk₀ hk₁ hint (fun x _ => hn x)
  have hh := hl (fun z => f (c + a + z)) (fun _ => translate_holomorphic (hf _))
  simp only [pMean, translate_deficit] at hh
  simp only [add_assoc] at hh
  have hK : (∫ y in ball (0 : E) r, K y * H (a + y)) =
      ∫ y in ball (0 : E) r, H (a + y) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp [K, ballIndicator, hy]
  rw [hK, show (∫ y, K y) = volume.real (ball (0 : E) r) from integral_ballIndicator r] at hw
  rw [local_eq hp hf c, pMean]
  apply ENNReal.ofReal_le_ofReal
  apply lower_of_ratio hr hT (div_nonneg (integral_nonneg hn) measureReal_nonneg)
  refine hh.trans (Real.rpow_le_rpow (div_nonneg (integral_nonneg fun y => hn (a + y))
    measureReal_nonneg) ((div_le_iff₀ (volume_real_ball_pos _ hr)).mpr ?_) (inv_nonneg.mpr hp.le))
  exact hw.trans_eq (mul_right_comm _ _ _)

/-- A single-radius lower bound for all entire competitors controls the
optimal planar error with the infimum over centers inside the liminf. -/
theorem lower (hp : 1 ≤ p) (hr : 0 < r) (hδ : 0 ≤ δ) (hd : 1 ≤ d)
    (hl : ∀ g : E → Projectivization ℂ (Source d), (∀ x, HasHolomorphicLiftAt g x) →
      δ ≤ pMean (fun z => |projectiveDeficit g z|) p r) :
    δ ≤ MomentCost.error (ENNReal.ofReal p) d := by
  have hp' := zero_lt_one.trans_le hp
  have hratio : Tendsto (fun T : ℝ => 1 - r / T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul r)
  have hlim : Tendsto (fun T : ℝ => δ * ((1 - r / T) ^ 2) ^ p⁻¹) atTop (𝓝 δ) := by
    simpa using ((hratio.pow 2).rpow_const (.inr (inv_nonneg.mpr hp'.le))).const_mul δ
  rw [MomentCost.value _ hd]
  refine (ENNReal.toReal_ofReal hδ).symm.le.trans
    (ENNReal.toReal_mono (MomentCost.finite _ hd) ?_)
  refine le_iInf fun g => ?_
  rw [← (ENNReal.tendsto_ofReal hlim).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop r] with T hT
  exact le_iInf fun c => finite_radius hp' hr hT hl g.property c

end
end SedenionicHopf.MomentAverage
