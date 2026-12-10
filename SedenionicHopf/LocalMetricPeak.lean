import SedenionicHopf.LocalMetricTaylor
import SedenionicHopf.ProjectiveCapacity

/-!
# Local peaks of the normalized energy for Lemma 20.8

The Hilbert norm bound on the directional metric follows from the
coordinate trace. The first-order Taylor estimate then controls the
energy from below on balls of radius proportional to the reciprocal
of the largest local derivative.
-/

namespace SedenionicHopf.LocalMetricPeak

open Metric Set EuclideanWirtinger UniformProjectiveChart ProjectiveMetric
  AnalyticMetricDeficit ProjectiveCapacity LocalMetricTaylor

noncomputable section

variable {n d : ℕ} [NeZero n] {f : Source n → Projectivization ℂ (Source d)} {x : Source n}

omit [NeZero n] in
private theorem operator_sq_le (A : Source n →L[ℂ] Source d) (v : Source n) :
    ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 *
      ∑ j : Fin n, ‖A (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 := by
  let e : Fin n → Source n := fun j => EuclideanSpace.single j (1 : ℂ)
  have hv : v = ∑ j : Fin n, v j • e j := by
    ext j
    change v j = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) j)
      (∑ k : Fin n, v k • e k)
    rw [map_sum]
    simp [e, PiLp.projₗ, EuclideanSpace.single_apply]
  have hsum : ‖A v‖ ≤ ∑ j : Fin n, ‖v j‖ * ‖A (e j)‖ := by
    conv_lhs => rw [hv, map_sum]
    simpa only [map_smul, norm_smul] using
      norm_sum_le (Finset.univ) (fun j => A (v j • e j))
  have hnorm : ‖v‖ ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rw [hnorm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum _).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖v j‖) (fun j => ‖A (e j)‖))

private theorem energy_sum (f : Source n → Projectivization ℂ (Source d)) (x : Source n) :
    (n : ℝ) * energy f x =
      ∑ j : Fin n, projectiveDirectionalMetric f x (EuclideanSpace.single j (1 : ℂ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [energy, projectiveDeficit, sub_sub_cancel, HermitianTraceBound.energyDensity,
    mul_div_cancel₀ _ hn]
  rfl

/-- The directional metric is bounded by the actual trace. -/
theorem directional_le_trace (f : Source n → Projectivization ℂ (Source d)) (x v : Source n) :
    projectiveDirectionalMetric f x v ≤ n * energy f x * ‖v‖ ^ 2 := by
  let F := canonicalLift f x
  have h0 : F x ≠ 0 := norm_ne_zero_iff.mp (by simp [F])
  let A : Source n →L[ℂ] Source d :=
    (ContinuousLinearMap.id ℂ _ - vectorProjection (F x)).comp (fderiv ℂ F x)
  have hA (u : Source n) :
      projectiveDirectionalMetric f x u = ‖A u‖ ^ 2 / Real.pi := by
    change DirectionalFubiniStudy.directionalMetric F x u =
      ‖horizontal (F x) (fderiv ℂ F x u)‖ ^ 2 / Real.pi
    rw [DirectionalFubiniStudy.directionalMetric, ← horizontal_gram _ _ h0,
      show ‖F x‖ = 1 by simp [F]]
    simp
  rw [energy_sum, mul_comm, hA]
  simp_rw [hA]
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (operator_sq_le A v) Real.pi_pos.le

theorem radius_le_one : chartRadius ≤ 1 := by
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.two_le_pi])
  rw [chartRadius, div_le_iff₀ (by positivity)]
  linarith

private theorem local_variation {D : ℝ} (hD : 1 ≤ D)
    (hf : ∀ y ∈ ball x (chartRadius / (2 * D)),
      ProjectiveHolomorphic.HasHolomorphicLiftAt f y)
    (hm : ∀ y ∈ ball x (chartRadius / (2 * D)), n * energy f y ≤ 4 * D ^ 2)
    (v : Source n) (hv : ‖v‖ ≤ 1)
    {h : Source n} (hh : ‖h‖ ≤ (chartRadius / (2 * D)) / 8) :
    projectiveDirectionalMetric f x v - projectiveDirectionalMetric f (x + h) v ≤
      2 * chartExtensionBound (chartRadius / (2 * D)) *
        ((chartRadius / (2 * D)) / 4)⁻¹ * ‖h‖ := by
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hh' (y : Source n) (hy : y ∈ ball x (chartRadius / (2 * D))) (u : Source n) :
      projectiveDirectionalMetric f y u ≤ (2 * D) ^ 2 * ‖u‖ ^ 2 :=
    (directional_le_trace f y u).trans (mul_le_mul_of_nonneg_right
      ((hm y hy).trans_eq (by ring)) (sq_nonneg _))
  obtain ⟨p, hp, herr⟩ := exists_series (by positivity : 0 < 2 * D) hf hh' v hv 1
  have ha := herr h hh
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_one, hp.coeff_zero,
    pow_one, sub_sub_sub_cancel_right, Real.norm_eq_abs] at ha
  linarith [(abs_le.mp ha).1]

private theorem small_variation (n : ℕ) [NeZero n] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ D : ℝ, 1 ≤ D →
      η / D ≤ (chartRadius / (2 * D)) / 8 ∧
      (n : ℝ) * (2 * chartExtensionBound (chartRadius / (2 * D)) *
        ((chartRadius / (2 * D)) / 4)⁻¹ * (η / D)) ≤ D ^ 2 / 2 := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have hr := chartRadius_pos
  let K := chartExtensionBound (chartRadius / 2)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let η := chartRadius / (32 * K * n)
  have hη : η ≤ chartRadius / 16 := by
    have hKn : (1 : ℝ) ≤ K * n := one_le_mul_of_one_le_of_one_le hK hn
    exact div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  refine ⟨η, by dsimp [η]; positivity, by linarith [radius_le_one], ?_⟩
  intro D hD
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hB : chartExtensionBound (chartRadius / (2 * D)) ≤ K * D ^ 2 := by
    dsimp [K, chartExtensionBound]
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hD) (le_of_eq (by field_simp; ring))
  constructor
  · exact (div_le_div_of_nonneg_right hη hDp.le).trans_eq (by ring)
  · calc
      _ ≤ (n : ℝ) * (2 * (K * D ^ 2) * ((chartRadius / (2 * D)) / 4)⁻¹ * (η / D)) := by
        have : 0 ≤ η := by dsimp [η]; positivity
        gcongr
      _ = D ^ 2 / 2 := by dsimp [η]; field_simp; ring

/-- A fixed fraction of the central trace persists on a ball of radius
η/D once the trace is at most four times its central value D² on the
chart ball. The scale η depends only on the source dimension. -/
theorem exists_radius (n : ℕ) [NeZero n] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (D : ℝ), 1 ≤ D →
    ∀ {d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {x : Source n},
      (∀ y ∈ ball x (chartRadius / (2 * D)), ProjectiveHolomorphic.HasHolomorphicLiftAt f y) →
      (∀ y ∈ ball x (chartRadius / (2 * D)), n * energy f y ≤ 4 * D ^ 2) →
      n * energy f x = D ^ 2 →
      ∀ h : Source n, ‖h‖ ≤ η / D → D ^ 2 / 2 ≤ n * energy f (x + h) := by
  obtain ⟨η, hη, hη1, hηD⟩ := small_variation n
  refine ⟨η, hη, hη1, ?_⟩
  intro D hD d f x hf hm he h hh
  have hDp : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨hr, hB⟩ := hηD D hD
  let e : Fin n → Source n := fun i => EuclideanSpace.single i 1
  have hsum : n * energy f x - n * energy f (x + h) ≤ D ^ 2 / 2 := by
    rw [energy_sum, energy_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _j : Fin n, 2 * chartExtensionBound (chartRadius / (2 * D)) *
          ((chartRadius / (2 * D)) / 4)⁻¹ * (η / D) := by
        apply Finset.sum_le_sum
        intro j _
        apply (local_variation hD hf hm (e j) (by simp [e, EuclideanSpace.norm_single])
          (hh.trans hr)).trans
        have hrp := chartRadius_pos
        exact mul_le_mul_of_nonneg_left hh (mul_nonneg
          (mul_nonneg (by norm_num) (chartExtensionBound_nonneg _)) (by positivity))
      _ ≤ _ := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] using hB
  linarith

end
end SedenionicHopf.LocalMetricPeak
