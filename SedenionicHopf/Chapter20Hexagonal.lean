import SedenionicHopf.EllipticThetaFourier
import SedenionicHopf.EllipticThetaMetric
import SedenionicHopf.HexagonalEnergy

/-!
# Proposition 20.7 and the planar lower rate in Theorem 20.1

The target has d homogeneous coordinates. The output includes an actual
doubly periodic contractive projective curve and a limit for the supremum
over translated disks. All constants in the error estimate are independent
of d. The two parity constants describe the competitor, while the assertion
about the capacity is one-sided.
-/

namespace SedenionicHopf.Chapter20Hexagonal

open Filter EuclideanWirtinger UniformProjectiveChart ProjectiveCapacity
  EllipticThetaFourier EllipticThetaMetric HexagonalShell HexagonalNormalization
  PeriodicPotential PeriodicCapacity ExponentialAbsorption
open scoped Topology Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Two explicit periods on the same positive scale. The shape is
`hexTau = 1/2 + I * √3/2`, whose imaginary part is positive. -/
def Realized (d : ℕ) (a : ℝ) : Prop :=
  ∃ f : Source 1 → Projectivization ℂ (Source d), (∀ x, HasContractiveMetricAt f x) ∧
    (∃ l : ℝ, 0 < l ∧ Function.Periodic f (l • EuclideanSpace.single 0 (1 : ℂ)) ∧
      Function.Periodic f (l • EuclideanSpace.single 0 hexTau)) ∧
    Tendsto (maximalAverage f) atTop (𝓝 a)

theorem realized_le_capacity {d : ℕ} {a : ℝ} (h : Realized d a) : a ≤ capacity 1 d := by
  obtain ⟨_, hf, _, ht⟩ := h
  exact limit_le_capacity hf ht

theorem diagonal_identity {d : ℕ} (hd : 0 < d) :
    EllipticThetaSections.diagonal d hexTau = HexagonalEnergy.diagonal d := by
  funext z
  rw [diagonal_eq_series hd]
  simp only [angleA, angleB, hexTau_im, hexTau_re, HexagonalEnergy.diagonal,
    HexagonalEnergy.phaseA, HexagonalEnergy.phaseB]

/-- Relative maximum of the density before Brody rescaling. -/
def peak (d : ℕ) : ℝ := ⨆ z, HexagonalEnergy.energy d z / ((d : ℝ) / t0)

theorem realizes_reciprocal {d : ℕ} (hd : 0 < d)
    (hpos : ∀ z, 0 < HexagonalEnergy.diagonal d z)
    (hb : BddAbove (Set.range (fun z => HexagonalEnergy.energy d z / ((d : ℝ) / t0))))
    (hp : 0 < peak d) : Realized d (peak d)⁻¹ := by
  have hτ := hexTau_im_pos
  have hB : ∀ z, 0 < EllipticThetaSections.diagonal d hexTau z := by
    rw [diagonal_identity hd]
    exact hpos
  let F := euclideanLift d hexTau
  have hF := differentiable_euclideanLift d hτ
  have h0 : ∀ x, F x ≠ 0 := fun x => lift_ne_zero hd hτ (hB (x 0))
  have hc := periodic_error d hτ hB
  rw [hexTau_im] at hc
  let q : ℝ := d / t0
  have hq : 0 < q := div_pos (by positivity) t0_pos
  have hL : 0 < peak d * q := mul_pos hp hq
  have hm (x u : Source 1) : DirectionalFubiniStudy.directionalMetric F x u ≤
      peak d * q * ‖u‖ ^ 2 := by
    rw [directional_eq hd hτ hB, density hd hτ hB, hexTau_im, diagonal_identity hd]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp
      (show HexagonalEnergy.energy d (x 0) / q ≤ peak d from le_ciSup hb (x 0))) (sq_nonneg _)
  obtain ⟨hf, ht⟩ := normalized_competitor hF h0 hc hL hm
  have hs : 0 < (√(peak d * q))⁻¹ := by positivity
  refine ⟨_, hf, ⟨_, inv_pos.mpr hs, periods hd hτ h0 hs.ne'⟩, ?_⟩
  have he : q / (peak d * q) = (peak d)⁻¹ := by field_simp; ring
  change Tendsto _ _ (𝓝 (q / (peak d * q))) at ht
  rwa [he] at ht

/-- The theorem at all sufficiently large degrees, with the exact leading
coefficient and a single quantified bound on the remainder. -/
theorem proposition_20_7 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
      Realized d (peak d)⁻¹ ∧
      |(peak d)⁻¹ - (1 - coefficient d * d * r d)| ≤ C * d ^ 2 * r d ^ 2 ∧
      1 - capacity 1 d ≤ coefficient d * d * r d + C * d ^ 2 * r d ^ 2 := by
  obtain ⟨C, hC, he⟩ := HexagonalEnergy.normalized_expansion
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, HexagonalEnergy.eventually_diagonal,
    HexagonalEnergy.eventually_bddAbove, eventually_gt_atTop 0] with d hd hB hb hdpos
  have hp : 0 < peak d := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hd.1
  have hreal := realizes_reciprocal hdpos
    (fun z => by linarith [(abs_le.mp (hB z)).1]) hb hp
  refine ⟨hreal, hd.2, ?_⟩
  have herr : |(peak d)⁻¹ - (1 - coefficient d * d * r d)| ≤ C * d ^ 2 * r d ^ 2 := hd.2
  linarith [(abs_le.mp herr).1, realized_le_capacity hreal]

private theorem constant_realized {d : ℕ} (hd : 0 < d) : Realized d 0 := by
  let e : Source d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he : e ≠ 0 := norm_ne_zero_iff.mp (by simp [e])
  let F : Source 1 → Source d := fun _ => e
  have h0 : ∀ x, F x ≠ 0 := fun _ => he
  have hF : Differentiable ℂ F := differentiable_const _
  have hc : HasCompactCell (error 0 F) := by
    refine ⟨{0}, isCompact_singleton, fun _ => ⟨0, rfl, fun z => ?_⟩⟩
    simp [error, F]
  refine ⟨project F h0, ?_, ⟨1, zero_lt_one, fun _ => rfl, fun _ => rfl⟩,
    mean_limit hF h0 hc⟩
  intro x
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, F, hF.differentiableOn,
    fun _ _ => he, fun _ _ => rfl, fun u => ?_⟩
  simp [DirectionalFubiniStudy.directionalMetric, F, sq_nonneg]

/-- A uniform statement over all positive d. Only the finitely many degrees
below the asymptotic threshold may use a constant map. -/
theorem all_degrees :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → ∃ a : ℝ, Realized d a ∧
      |a - (1 - coefficient d * d * r d)| ≤ C * d ^ 2 * r d ^ 2 ∧
      1 - capacity 1 d ≤ coefficient d * d * r d + C * d ^ 2 * r d ^ 2 := by
  obtain ⟨C, hC, he⟩ := proposition_20_7
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let ratio (d : ℕ) := |0 - (1 - coefficient d * d * r d)| / ((d : ℝ) ^ 2 * r d ^ 2)
  obtain ⟨K, hK⟩ := ((Set.finite_lt_nat N).image ratio).bddAbove
  refine ⟨max C K, hC.trans (le_max_left _ _), fun d hd => ?_⟩
  have h : ∃ a : ℝ, Realized d a ∧
      |a - (1 - coefficient d * d * r d)| ≤ max C K * d ^ 2 * r d ^ 2 := by
    by_cases h : N ≤ d
    · have hl := (hN d h).2.1
      exact ⟨_, (hN d h).1, hl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (sq_nonneg _))⟩
    · have hk : ratio d ≤ max C K :=
        (hK (Set.mem_image_of_mem ratio (show d ∈ {d : ℕ | d < N} from lt_of_not_ge h))).trans
          (le_max_right _ _)
      have hr := r_pos d
      refine ⟨0, constant_realized hd, ?_⟩
      rw [mul_assoc (max C K)]
      exact (div_le_iff₀ (by positivity : 0 < (d : ℝ) ^ 2 * r d ^ 2)).mp hk
  obtain ⟨a, ha, herr⟩ := h
  exact ⟨a, ha, herr, by linarith [(abs_le.mp herr).1, realized_le_capacity ha]⟩

theorem planar_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      1 - capacity 1 d ≤ C * d * Real.exp (-(π / √3) * d) := by
  obtain ⟨C, hC, he⟩ := proposition_20_7
  refine ⟨4 * √3 * π + C, by positivity, ?_⟩
  filter_upwards [he, dr_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)] with d hd hsmall
  rw [show Real.exp (-(π / √3) * d) = r d by unfold r; congr 1; ring]
  refine hd.2.2.trans ?_
  have hpos : 0 ≤ (d : ℝ) * r d := mul_nonneg (Nat.cast_nonneg _) (r_pos _).le
  have hsq : ((d : ℝ) * r d) ^ 2 ≤ (d : ℝ) * r d := by
    rw [sq]; exact mul_le_of_le_one_right hpos hsmall.le
  linarith only [mul_le_mul_of_nonneg_right (coefficient_le d) hpos,
    mul_le_mul_of_nonneg_left hsq hC]

/-- Unconditional lower half of the planar rate assertion in 20.1. -/
theorem planar_liminf :
    π / √3 ≤ liminf (fun d : ℕ => -Real.log (1 - capacity 1 d) / d) atTop := by
  obtain ⟨C, hC, he⟩ := planar_gap
  have h := SharpRateReduction.liminf_of_lattice_bound (n := 1) (B := π / √3) hC
  simp only [dimensionScale, Nat.cast_one, div_one, Real.rpow_one, Nat.floor_natCast] at h
  exact h he

/-- Only the sharp planar Fourier test is still needed for the full limit. -/
theorem planar_limit_of_test {a : SchwartzMap (Source 1) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hexp : FourierTestMargin.exponent a = π / √3) :
    Tendsto (fun d : ℕ => -Real.log (1 - capacity 1 d) / d) atTop (𝓝 (π / √3)) := by
  obtain ⟨C, hC, he⟩ := planar_gap
  have h := SharpRateReduction.limit_of_lattice_bound ha h0 haReal haSign hC
  simp only [dimensionScale, Nat.cast_one, div_one, Real.rpow_one, Nat.floor_natCast, hexp] at h
  exact h he

end
end SedenionicHopf.Chapter20Hexagonal
