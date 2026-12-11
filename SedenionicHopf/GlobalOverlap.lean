import SedenionicHopf.Chapter20Patch

/-!
# Integrated overlap on bounded displacements

Use the first endpoint as the center of a patch for the second endpoint.
The operator estimate on that ball bounds the row integral by a constant
times the trace density of the first endpoint. Its integral costs just
one power of the window volume.
-/

namespace SedenionicHopf.GlobalOverlap

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  WindowDecay PatchVectors PatchMatrix
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S R ε A : ℝ} {G : Source n → Source d}

private theorem displacement {q : Source n → Source n → ℝ}
    (hi : Integrable (Function.uncurry q) (volume.prod volume)) (r : ℝ) :
    (∫ h in ball (0 : Source n) r, ∫ x, q (x + (1/2:ℝ) • h) (x - (1/2:ℝ) • h)) =
      ∫ z, ∫ w in ball z r, q z w := by
  classical
  let D := {p : Source n × Source n | p.2 ∈ ball p.1 r}
  have hd : MeasurableSet D := measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  let k := fun z w => D.indicator (Function.uncurry q) (z,w)
  have hk : Integrable (Function.uncurry k) (volume.prod volume) := hi.indicator hd
  have he (z : Source n) : k z = (ball z r).indicator (q z) := by
    funext w
    simp only [k,D,Set.indicator,Set.mem_setOf_eq,Function.uncurry]
  calc
    _ = ∫ h, ∫ x, k (x + (1/2:ℝ) • h) (x - (1/2:ℝ) • h) := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with h
      have hh (x : Source n) :
          (x - (1/2:ℝ) • h) ∈ ball (x + (1/2:ℝ) • h) r ↔ h ∈ ball 0 r := by
        rw [mem_ball, dist_comm, dist_eq_norm,
          show x + (1/2:ℝ) • h - (x - (1/2:ℝ) • h) = h by module, mem_ball_zero_iff]
      by_cases h₀ : h ∈ ball 0 r
      · simp only [he, Set.indicator_of_mem h₀, Set.indicator_of_mem ((hh _).mpr h₀)]
      · simp only [he, Set.indicator_of_not_mem h₀,
          Set.indicator_of_not_mem (mt (hh _).mp h₀), integral_zero]
    _ = ∫ p, k p.1 p.2 ∂volume.prod volume := integral_midpoint_eq (q := k) hk
    _ = _ := by
      rw [integral_prod (fun p : Source n × Source n => k p.1 p.2) hk]
      simp only [he, integral_indicator measurableSet_ball]

private theorem norm_vector_sq (T S : ℝ) (G : Source n → Source d) (z : Source n) :
    ‖vector T S G z‖ ^ 2 = density (1 + (S^2)⁻¹) (field T G) z := by
  rw [vector_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
    ← Real.exp_add, add_halves, density_eq, ProjectiveProjector.normSq_eq_euclidean_norm_sq]
  rfl

/-- On each patch the integrated row is dominated by the trace density
at the center times the operator bound. -/
theorem row (hg : Good T ε G) (hε : ε ≤ 1)
    (hp : Chapter20Patch.Bounds T S R 5 A G) (z : Source n) :
    (∫ w in ball z (5*R), traceOverlap (1 + (S^2)⁻¹) (field T G) z w) ≤
      A * density (1 + (S^2)⁻¹) (field T G) z := by
  let u := vector T S G
  let F := PatchSchur.frame u (ball z (5*R))
  have h : ‖F‖ ≤ A := by
    have h₁ := (hp z z).2
    simp only [operator_eq] at h₁
    exact h₁
  rw [← norm_vector_sq]
  simp_rw [overlap_eq, norm_inner_symm (vector T S G z)]
  rw [← PatchSchur.diag_frame u (continuous_vector S hg hε)]
  calc
    _ ≤ ‖u z‖ * ‖F (u z)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u z‖ * (A * ‖u z‖) := mul_le_mul_of_nonneg_left
      ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by unfold u; ring

private theorem bound (hg : Good T ε G) (hε : ε ≤ 1) (hS : 0 < S) (hA : 0 ≤ A)
    (hp : Chapter20Patch.Bounds T S R 5 A G) :
    let l := 1 + (S^2)⁻¹
    (∫ h in ball (0 : Source n) (5*R), ∫ x, traceOverlap l (field T G)
      (x + (1/2:ℝ) • h) (x - (1/2:ℝ) • h)) ≤ A * (8 ^ n * 2 ^ 2) * (S^2/2)^n := by
  intro l
  have hi := BargmannInput.integrable hg hε
  have hF : Continuous (field T G) := BargmannLift.continuous_lift (ComplexStructure.canonical n) hi
  have hl : 0 < l := by unfold l; positivity
  have hb : Integrable (density l (field T G)) :=
    Chapter20GaussianCorrelation.integrable_density (ComplexStructure.canonical n) hl hi
  have hmass := BargmannLift.window_density_integral_le (ComplexStructure.canonical n) n
    (BargmannInput.dim n) (G := fun w j => G w j) hi (by norm_num : (0 : ℝ) ≤ 2)
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        exact weighted_le hg hε hw) hS
  rw [displacement (q := traceOverlap l (field T G)) (integrable_traceOverlap l hF hb)]
  calc
    _ ≤ ∫ z, A * density l (field T G) z := by
      refine integral_mono_of_nonneg ?_ (hb.const_mul A) (Eventually.of_forall (row hg hε hp))
      exact Eventually.of_forall fun z => integral_nonneg (traceOverlap_nonneg l _ z)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc A]
      exact mul_le_mul_of_nonneg_left hmass hA

/-- Physical bound for the correlation on the 5R displacement ball,
uniform in the target dimension and the lifted field. -/
theorem physical (n : ℕ) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hμ : 0 < μ)
    (C : ℝ) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source n → Source d},
      let R := Real.sqrt (μ * Q + 1)
      let S := width κ Q
      let l := 1 + (S^2)⁻¹
      Good (Q^2) (C * Q^p * Real.exp (-B * Q)) G →
      (∫ h in ball (0 : Source n) (5*R), ∫ x, traceOverlap l (field (Q^2) G)
        (x + (1/2:ℝ) • h) (x - (1/2:ℝ) • h)) ≤ K * (S^2/2)^n := by
  obtain ⟨A,hA,hp⟩ := Chapter20Patch.patch33 n hB hκ hμ C 5 p
  refine ⟨A * (8 ^ n * 2 ^ 2), by positivity, ?_⟩
  filter_upwards [hp, width_large hκ, ExponentialAbsorption.eventually_pow_mul_exp_le C p hB]
    with Q h hS hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G R S l hg
  exact bound hg hε (zero_lt_one.trans_le hS) hA.le (h hg)

end
end SedenionicHopf.GlobalOverlap
