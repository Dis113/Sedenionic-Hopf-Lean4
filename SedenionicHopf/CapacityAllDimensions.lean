import SedenionicHopf.CapacityMonotone
import SedenionicHopf.ExponentialAbsorption

/-!
# Extending the quantitative capacity bound to every target dimension

Monotonicity propagates a strict gap down to the finitely many dimensions
below the asymptotic threshold. For d greater than one, the square-root
correction is positive and absorbs their errors into a single constant.
For d equal to one the projective target is a singleton, so the actual
energy and the capacity are both zero.
-/

namespace SedenionicHopf.CapacityAllDimensions

open Filter Metric MeasureTheory
open EuclideanWirtinger ProjectiveMetric ProjectiveCapacity CapacityMonotone
  ExponentialAbsorption

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

private theorem single_line (p q : Projectivization ℂ (Source 1)) : p = q := by
  have htop (v : Projectivization ℂ (Source 1)) : v.submodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [v.finrank_submodule, finrank_euclideanSpace_fin]
  exact Projectivization.submodule_injective ((htop p).trans (htop q).symm)

/-- Every map to the projective space of one homogeneous coordinate has zero energy. -/
theorem deficit_one {n : ℕ} (f : Source n → Projectivization ℂ (Source 1))
    (x : Source n) : projectiveDeficit f x = 1 := by
  let F : Source n → Source 1 := fun _ => (f x).rep
  have hF : DifferentiableOn ℂ F Set.univ := differentiableOn_const _
  have h0 : ∀ y ∈ Set.univ, F y ≠ 0 := fun _ _ => (f x).rep_nonzero
  have hr : ∀ y (hy : y ∈ Set.univ), Projectivization.mk ℂ (F y) (h0 y hy) = f y :=
    fun _ _ => single_line _ _
  rw [projectiveDeficit_eq_of_lift isOpen_univ (Set.mem_univ x) hF h0 hr]
  simp [HermitianTraceBound.energyDensity, DirectionalFubiniStudy.directionalMetric, F]

theorem capacity_one (n : ℕ) [NeZero n] : capacity n 1 = 0 := by
  refine le_antisymm ?_ (capacity_nonneg _ _)
  have h : capacity n 1 ≤ 1 - 1 := by
    apply capacity_le_of_mean_deficit n 1 le_rfl (L := 1) zero_lt_one
    intro f _ x
    have hv := BallAverages.volume_real_ball_pos x (by norm_num : (0 : ℝ) < 1)
    simp only [meanDeficitAt, deficit_one, setIntegral_const, smul_eq_mul, mul_one,
      div_self hv.ne', le_refl]
  simpa using h

/-- An eventual strict gap implies a strict gap in every smaller dimension. -/
theorem gap_pos (n : ℕ) [NeZero n]
    (he : ∀ᶠ D : ℕ in atTop, 0 < 1 - capacity n D) (d : ℕ) :
    0 < 1 - capacity n d := by
  obtain ⟨D, hD, hd⟩ := (he.and (eventually_ge_atTop d)).exists
  exact hD.trans_le (sub_le_sub_left (capacity_mono n hd) _)

/-- A quantitative upper bound at all sufficiently large dimensions gives the
same leading coefficient for all d ≥ 1 after increasing the correction constant. -/
theorem all_dimensions (n : ℕ) [NeZero n] {B M : ℝ} (hB : 0 < B) (hM : 0 < M)
    (he : ∀ᶠ d : ℕ in atTop, let Q := dimensionScale n d
      0 < 1 - capacity n d ∧
        -Real.log (1 - capacity n d) ≤ B * Q + M * Real.sqrt (Q * Real.log Q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → let Q := dimensionScale n d
      0 < 1 - capacity n d ∧
        -Real.log (1 - capacity n d) ≤ B * Q + C * Real.sqrt (Q * Real.log Q) := by
  have hp := gap_pos n (he.mono fun _ h => h.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let loss (d : ℕ) := Real.sqrt (dimensionScale n d * Real.log (dimensionScale n d))
  let ratio (d : ℕ) := (-Real.log (1 - capacity n d) - B * dimensionScale n d) / loss d
  obtain ⟨K, hK⟩ := ((Set.finite_lt_nat N).image ratio).bddAbove
  refine ⟨max M K, hM.trans_le (le_max_left _ _), ?_⟩
  intro d hd
  refine ⟨hp d, ?_⟩
  by_cases h : N ≤ d
  · exact (hN d h).2.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) _)
  rcases hd.eq_or_lt with hd | hd
  · subst d
    simpa [capacity_one, dimensionScale] using hB.le
  · have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hQ : 1 < dimensionScale n d := Real.one_lt_rpow (by exact_mod_cast hd) (by positivity)
    have hpos : 0 < loss d := Real.sqrt_pos.2
      (mul_pos (zero_lt_one.trans hQ) (Real.log_pos hQ))
    have hratio : ratio d ≤ max M K :=
      (hK (Set.mem_image_of_mem ratio (show d ∈ {d : ℕ | d < N} from lt_of_not_ge h))).trans
        (le_max_right _ _)
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ hpos).mp hratio)

end
end SedenionicHopf.CapacityAllDimensions
