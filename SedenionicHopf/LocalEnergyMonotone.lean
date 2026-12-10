import SedenionicHopf.LocalEnergyMean
import SedenionicHopf.RadialTrace

/-!
# A weighted monotonicity formula for the actual Fubini--Study energy

The polynomial weight vanishes to second order at the boundary.
This avoids surface integrals, and the same weight detects a large
metric on a smaller concentric ball.
-/

namespace SedenionicHopf.LocalEnergyMonotone

open Set Metric MeasureTheory EuclideanWirtinger ProjectiveMetric
  ProjectiveHolomorphic PeriodicPotential LocalEnergyMean RadialMean
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} [NeZero n] {f : Source n → Projectivization ℂ (Source d)}
  {c : Source n}

/-- The weighted t²-scaled mean of normalized energy is nondecreasing. -/
theorem monotone (hf : ∀ z ∈ ball c (20 * Real.sqrt (n : ℝ)), HasHolomorphicLiftAt f z) :
    MonotoneOn (mass f c) (Ioc (0 : ℝ) 1) := by
  obtain ⟨v,hv,hp,he⟩ := local_potential hf
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      4 * π * n * mass f c t = 4 * flux v t := by
    unfold flux
    rw [← RadialTrace.trace_integral hv ht.1 ht.2, mass, mul_left_comm, ← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    have hm : t • y ∈ ball (0 : Source n) 1.5 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
      rw [mem_closedBall, dist_zero_right] at hy
      exact (mul_le_one₀ ht.2 (norm_nonneg _) hy).trans_lt (by norm_num)
    dsimp only
    rw [he _ hm]
    ring
  intro a ha b hb hab
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * π * n)
  rw [heq _ ha, heq _ hb]
  exact mul_le_mul_of_nonneg_left
    (flux_mono hv hp (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb) hab) (by norm_num)

/-- An outer scale chosen before the target dimension and all maps.
Smallness is required only of the integral of a majorant on the given set. -/
theorem small_mass (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < δ ∧
      ∀ {d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {U : Set (Source n)}
        {g : Source n → ℝ}, MeasurableSet U →
        (∀ x ∈ U, HasHolomorphicLiftAt f x) → ContinuousOn g U → IntegrableOn g U →
        (∀ x ∈ U, |projectiveDeficit f x| ≤ g x) → (∫ x in U, g x) ≤ δ →
        ∀ c : Source n, ball c (20 * Real.sqrt (n : ℝ)) ⊆ U →
        ∀ t : ℝ, 0 < t → t ≤ R → mass f c t ≤ ε := by
  let V := volume.real (closedBall (0 : Source n) 1) + 1
  have hV : 0 < V := by unfold V; positivity
  let R := min 1 (Real.sqrt (ε / V))
  have hR : 0 < R := by unfold R; positivity
  have h1 : R ≤ 1 := min_le_left _ _
  have hRV : R ^ 2 * V ≤ ε :=
    (le_div_iff₀ hV).mp ((pow_le_pow_left₀ hR.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity)))
  refine ⟨R,R ^ Module.finrank ℝ (Source n),hR,h1,by positivity,?_⟩
  intro d f U g hu hf hg hi he hsmall c hc t ht htR
  have hsub : closedBall c R ⊆ U := by
    have hn : 1 ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    exact (closedBall_subset_ball (by linarith : R < 20 * Real.sqrt (n : ℝ))).trans hc
  exact (monotone (fun z hz => hf z (hc hz)) ⟨ht,htR.trans h1⟩ ⟨hR,h1⟩ htR).trans
    ((mass_bound hf hR hsub hg hi he hu hsmall).trans hRV)

end
end SedenionicHopf.LocalEnergyMonotone
