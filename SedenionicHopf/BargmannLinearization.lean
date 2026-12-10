import SedenionicHopf.BargmannInput
import SedenionicHopf.BargmannApproximation
import SedenionicHopf.GaussianWindowNorms
import SedenionicHopf.GaussianCutoff

/-!
# Gaussian linearization before the shell estimate

Use the same field and trace density as in Lemma 20.9. The error
has three contributions: the omitted part of the Bargmann integral,
the quadratic remainder of the exponential and the Gaussian tail.
-/

namespace SedenionicHopf.BargmannLinearization

open MeasureTheory Metric EuclideanWirtinger BargmannLift ControlledHolomorphicGauge
  GaussianCorrelationConsequences GaussianWindowNorms GaussianCutoff BargmannInput
open scoped Real ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T S ε : ℝ}

def traceDensity (T S : ℝ) (G : Source n → Source d) :=
  density (1 + (S ^ 2)⁻¹) (field T G)

def remainder (T S : ℝ) (G : Source n → Source d) (x : Source n) : ℝ :=
  traceDensity T S G x - W S x - W S x * (theta T x * potentialError G x)

def decayCoeff (n : ℕ) : ℝ := (2 ^ n * 2 + 2) * (2 * 4 ^ n * 2)
def coarse (n : ℕ) : ℝ := (2 ^ n * 2) ^ 2 + 2

def errorBound (n : ℕ) (T S ε : ℝ) : ℝ :=
  decayCoeff n * Real.exp (-π * T ^ 2 / 16) + ε ^ 2 +
    coarse n * Real.exp (-π * T ^ 2 / (32 * S ^ 2))

theorem errorBound_nonneg (n : ℕ) (T S ε : ℝ) : 0 ≤ errorBound n T S ε := by
  unfold errorBound decayCoeff coarse
  positivity

theorem factorization (T S : ℝ) (G : Source n → Source d) (x : Source n) :
    traceDensity T S G x = weightedNorm (toEuclidean ∘ field T G) x ^ 2 * W S x := by
  rw [traceDensity, density_eq, ProjectiveProjector.normSq_eq_euclidean_norm_sq]
  change Real.exp (-π * (1 + (S ^ 2)⁻¹) * ‖x‖ ^ 2) * ‖(toEuclidean ∘ field T G) x‖ ^ 2 = _
  rw [weightedNorm, W, mul_pow, ← Real.exp_nat_mul, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, mul_comm]
  congr 2
  push_cast
  ring

theorem density_bounds (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (x : Source n) :
    0 ≤ traceDensity T S G x ∧ traceDensity T S G x ≤ (2 ^ n * 2) ^ 2 * W S x := by
  refine ⟨density_nonneg _ _ _, ?_⟩
  rw [factorization]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by unfold weightedNorm; positivity) (weighted_extension hg hε x) 2) (Real.exp_pos _).le

private theorem factor_error (T S : ℝ) (G : Source n → Source d) (x : Source n) :
    |remainder T S G x| =
      |weightedNorm (toEuclidean ∘ field T G) x ^ 2 - 1 - theta T x * potentialError G x| *
        W S x := by
  rw [remainder, factorization]
  conv_rhs => rhs; rw [← abs_of_nonneg (show 0 ≤ W S x from (Real.exp_pos _).le)]
  rw [← abs_mul]
  congr 1
  ring

theorem global_bound (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (x : Source n) :
    |remainder T S G x| ≤ coarse n * W S x := by
  have hv : |theta T x * potentialError G x| ≤ 1 := by
    by_cases hx : x ∈ ball (0 : Source n) (T/3)
    · rw [abs_mul, abs_of_nonneg (theta_nonneg T x)]
      exact mul_le_one₀ (theta_le_one _ _) (abs_nonneg _)
        ((hg.2.2 x (ball_subset_ball (by linarith) hx)).trans hε)
    · rw [theta_eq_zero hT hx, zero_mul, abs_zero]
      norm_num
  rw [factor_error]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ W S x from (Real.exp_pos _).le)
  have h : weightedNorm (toEuclidean ∘ field T G) x ≤ 2 ^ n * 2 := weighted_extension hg hε x
  have hp : 0 ≤ weightedNorm (toEuclidean ∘ field T G) x := by unfold weightedNorm; positivity
  unfold coarse
  rw [abs_le] at hv ⊢
  constructor <;> linarith [pow_le_pow_left₀ hp h 2, sq_nonneg (weightedNorm
    (toEuclidean ∘ field T G) x), sq_nonneg ((2 : ℝ) ^ n * 2)]

theorem inner_bound (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ)
    (x : Source n) (hx : x ∈ ball (0 : Source n) (T/4)) :
    |remainder T S G x| ≤ (decayCoeff n * Real.exp (-π * T ^ 2 / 16) + ε ^ 2) * W S x := by
  have hxt : x ∈ ball (0 : Source n) T := ball_subset_ball (by linarith) hx
  let F := toEuclidean ∘ field T G
  have hp : |weightedNorm F x - weightedNorm G x| ≤
      2 * 4 ^ n * 2 * Real.exp (-π * T ^ 2 / 16) := by
    rw [weightedNorm, weightedNorm, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.exp_pos _).le).trans ?_
    exact BargmannApproximation.approximation hT hg.1 (BargmannInput.integrable hg hε)
      (by norm_num : (0 : ℝ) ≤ 2) (fun _ hw => weighted_le hg hε hw)
      (ball_subset_ball (by linarith) hx)
  have hd : |weightedNorm F x ^ 2 - weightedNorm G x ^ 2| ≤
      decayCoeff n * Real.exp (-π * T ^ 2 / 16) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ weightedNorm F x + weightedNorm G x by
      unfold weightedNorm; positivity), decayCoeff, mul_assoc]
    exact mul_le_mul (add_le_add (weighted_extension hg hε x) (weighted_le hg hε hxt)) hp
      (abs_nonneg _) (by positivity)
  have hv := hg.2.2 x hxt
  have he := (Real.abs_exp_sub_one_sub_id_le (hv.trans hε)).trans
    (sq_le_sq.mpr (hv.trans (le_abs_self ε)))
  rw [← weightedNorm_sq (hg.2.1 x hxt)] at he
  rw [factor_error, theta_eq_one hT hx, one_mul]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ W S x from (Real.exp_pos _).le)
  have hh := (abs_add_le _ _).trans (add_le_add hd he)
  convert hh using 2
  unfold F
  ring

theorem continuous_remainder (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) :
    Continuous (remainder T S G) := by
  have hc : Continuous (traceDensity T S G) := continuous_density _
    (continuous_lift (ComplexStructure.canonical n) (G := fun w j => G w j)
      (BargmannInput.integrable hg hε))
  have hw : Continuous (W (n := n) S) := by unfold W; fun_prop
  exact (hc.sub hw).sub (hw.mul (smooth_mul hT (BargmannInput.smooth hg)).continuous)

/-- Quantitative form of the two norm estimates in equation linear33. -/
theorem linearize [NeZero n] (hS : 0 < S) (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) :
    let e := remainder T S G
    Integrable e ∧ Integrable (fun x => e x ^ 2) ∧
      (∫ x, |e x|) ≤ errorBound n T S ε * (2 * S ^ 2) ^ n ∧
      Real.sqrt (∫ x, e x ^ 2) ≤ errorBound n T S ε * S ^ n := by
  exact bounds hS (errorBound_nonneg _ _ _ _)
    (continuous_remainder hT hg hε S).aestronglyMeasurable
    (combine hS hT (by unfold decayCoeff; positivity) (by unfold coarse; positivity)
      (inner_bound hT hg hε S) (global_bound hT hg hε S))

end
end SedenionicHopf.BargmannLinearization
