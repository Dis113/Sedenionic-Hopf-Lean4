import SedenionicHopf.WindowNorm
import SedenionicHopf.WindowSymbol
import SedenionicHopf.GaussianWindowCenter

/-!
# Physical-space bounds for the Fourier commutator

Applying Parseval before estimating the entries retains the exact
Hilbert–Schmidt norm of the discrepancy. The terminal estimate only
uses the potential bound and the exact Gaussian volume.
-/

namespace SedenionicHopf.WindowPhysical

open MeasureTheory Metric Filter EuclideanWirtinger WindowSymbol WindowNorm
  GaussianWindowNorms MetricDiscrepancy ControlledHolomorphicGauge BargmannInput
open scoped Real FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {U : Source n → ℝ} {G : Source n → Source d}
  {f : Source n → Projectivization ℂ (Source d)} {T S ε C : ℝ}

/-- Hilbert–Schmidt norm of the transform of the windowed mixed Hessian. -/
def matrix (U v : Source n → ℝ) (ξ : Source n) : ℝ :=
  Real.sqrt (∑ i : Fin n × Fin n, ‖𝓕 (entry U v i.1 i.2) ξ‖ ^ 2)

private theorem integrable_sq {u : Source n → ℂ}
    (hc : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Integrable (fun x => ‖u x‖ ^ 2) := by
  apply (hc.continuous.norm.pow 2).integrable_of_hasCompactSupport
  simp only [sq]
  exact hs.norm.mul_left

private theorem matrix_parseval {v : Source n → ℝ}
    (h : ∀ j k, ContDiff ℝ ∞ (entry U v j k) ∧ HasCompactSupport (entry U v j k)) :
    let F := fun x => ∑ i : Fin n × Fin n, ‖entry U v i.1 i.2 x‖ ^ 2
    Continuous (matrix U v) ∧ Integrable (fun ξ => matrix U v ξ ^ 2) ∧
      Integrable F ∧ (∫ ξ, matrix U v ξ ^ 2) = ∫ x, F x := by
  intro F
  have hp (i : Fin n × Fin n) := parseval (h i.1 i.2).1 (h i.1 i.2).2
  have hi (i : Fin n × Fin n) := integrable_sq (h i.1 i.2).1 (h i.1 i.2).2
  refine ⟨(continuous_finset_sum _ fun i _ => (hp i).1.norm.pow 2).sqrt, ?_⟩
  have he (ξ : Source n) : matrix U v ξ ^ 2 =
      ∑ i : Fin n × Fin n, ‖𝓕 (entry U v i.1 i.2) ξ‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => (hp i).2.1),
    integrable_finset_sum _ (fun i _ => hi i), ?_⟩
  unfold F
  rw [integral_finset_sum _ (fun i _ => (hp i).2.1),
    integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (hp i).2.2

private theorem matrix_density (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y) (U : Source n → ℝ) {x : Source n} (hx : x ∈ ball 0 T) :
    (∑ i : Fin n × Fin n, ‖entry U (potentialError G) i.1 i.2 x‖ ^ 2) =
      U x ^ 2 * (π ^ 2 * hs f x ^ 2) := by
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn isOpen_ball hg.1
  have he := form_apply_of_lift isOpen_ball ha hg.2.1 hrep hx
  rw [hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type]
  simp only [entry, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum, e]

/-- The exact coefficient π occurs once, from the normalization of the
mixed Hessian in the projective metric. Restriction can only lower the norm. -/
theorem bound (A : Set (Source n))
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G)
    (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T), Projectivization.mk ℂ (G y)
      (hg.2.1 y hy) = f y)
    (hi : IntegrableOn (fun x => W S x ^ 2 * hs f x ^ 2) (ball 0 T))
    (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x) :
    Bound A (matrix U (potentialError G))
      (C * π * Real.sqrt (∫ x in ball (0 : Source n) T, W S x ^ 2 * hs f x ^ 2)) := by
  let F := fun x => ∑ i : Fin n × Fin n, ‖entry U (potentialError G) i.1 i.2 x‖ ^ 2
  have hz (x : Source n) (hx : x ∉ ball 0 T) : F x = 0 := by
    have hu := image_eq_zero_of_nmem_tsupport (fun h => hx (hU.2.2 h))
    simp [F, entry, hu]
  obtain ⟨hc,hf,hF,he⟩ := matrix_parseval
    (entry_regular hU.1 hU.2.1 hU.2.2 (BargmannInput.smooth hg))
  refine ⟨hc, fun _ => Real.sqrt_nonneg _, hf.integrableOn, Real.sqrt_le_iff.mpr
    ⟨by positivity, ?_⟩⟩
  refine (setIntegral_le_integral hf (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => by positivity), ← integral_const_mul]
  apply setIntegral_mono_on hF.integrableOn (hi.const_mul _) measurableSet_ball
  intro x hx
  rw [matrix_density hg hrep U hx]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (hm x) 2
  rw [sq_abs] at hu
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ π ^ 2 * hs f x ^ 2)).trans_eq
    (by ring)

/-- Estimate the final unresolved potential term after finitely many
commutations, with the original Gaussian normalization. -/
theorem terminal (A : Set (Source n))
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G) (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x)
    (hS : 0 < S) (hε : 0 ≤ ε) :
    Bound A (fun ξ => ‖𝓕 (fun y => (↑(U y * potentialError G y) : ℂ)) ξ‖)
      (C * ε * Real.sqrt ((S ^ 2 / 2) ^ n)) := by
  have hw := GaussianWindowCenter.window_mass n hS (by norm_num : (0 : ℝ) < 2)
  simp only [Real.rpow_two, div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul] at hw
  obtain ⟨hs,hc⟩ := product_regular hU.1 hU.2.1 hU.2.2 (BargmannInput.smooth hg)
  obtain ⟨hf,hi,he⟩ := parseval hs hc
  refine ⟨hf.norm, fun _ => norm_nonneg _, hi.integrableOn,
    Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [he, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (S ^ 2 / 2) ^ n),
    ← hw.2, ← integral_const_mul]
  apply integral_mono (integrable_sq hs hc) (hw.1.const_mul _)
  intro x
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  by_cases hx : x ∈ ball 0 T
  · rw [mul_right_comm C]
    exact mul_le_mul (hm x) (hg.2.2 x hx) (abs_nonneg _) ((abs_nonneg _).trans (hm x))
  · have hu := image_eq_zero_of_nmem_tsupport (fun h => hx (hU.2.2 h))
    rw [hu, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC hε) (Real.exp_pos _).le

end
end SedenionicHopf.WindowPhysical
