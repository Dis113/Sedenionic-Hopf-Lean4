import SedenionicHopf.BargmannEntire
import SedenionicHopf.WindowDecay

/-!
# Gaussian-weighted vectors for the patch estimates in Theorem 20.13
-/

namespace SedenionicHopf.PatchVectors

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput BargmannEntire
  GaussianCorrelationConsequences GaussianWindowNorms WindowDecay
open scoped Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S ε Q κ : ℝ} {G : Source n → Source d}

def raw (G : Source n → Source d) (x : Source n) : Source d :=
  Real.exp (-π * ‖x‖ ^ 2 / 2) • G x

def damp (S : ℝ) (x : Source n) : ℝ :=
  Real.exp (-π * ‖x‖ ^ 2 / (2 * S ^ 2))

/-- The weighted vector whose outer product is the matrix field of Lemma 20.9. -/
def vector (T S : ℝ) (G : Source n → Source d) (x : Source n) : Source d :=
  damp S x • raw (extension T G) x

theorem raw_norm (G : Source n → Source d) (x : Source n) :
    ‖raw G x‖ = weightedNorm G x := by
  rw [raw, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm, weightedNorm]

theorem damp_le (S : ℝ) (x : Source n) : damp S x ≤ 1 := by
  rw [damp, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (by positivity)

theorem continuous_vector (S : ℝ) (hg : Good T ε G) (hε : ε ≤ 1) :
    Continuous (vector T S G) := by
  have h := (entire (G := G) (BargmannInput.integrable hg hε)).continuous
  unfold vector damp raw
  fun_prop

theorem norm_vector_le (S : ℝ) (hg : Good T ε G) (hε : ε ≤ 1) (x : Source n) :
    ‖vector T S G x‖ ≤ damp S x * (2 ^ n * 2) := by
  have hd : 0 ≤ damp S x := Real.exp_nonneg _
  rw [vector, norm_smul, Real.norm_of_nonneg hd, raw_norm]
  exact mul_le_mul_of_nonneg_left (weighted_extension hg hε x) hd

theorem uniform_norm (S : ℝ) (hg : Good T ε G) (hε : ε ≤ 1) (x : Source n) :
    ‖vector T S G x‖ ≤ 2 ^ n * 2 :=
  (norm_vector_le S hg hε x).trans (mul_le_of_le_one_left (by positivity) (damp_le _ _))

theorem raw_approx (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1)
    {x : Source n} (hx : x ∈ ball (0 : Source n) (T / 4)) :
    ‖raw (extension T G) x - raw G x‖ ≤ 2 * 4 ^ n * 2 * Real.exp (-π * T ^ 2 / 16) := by
  rw [raw, raw, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact BargmannApproximation.approximation hT hg.1 (BargmannInput.integrable hg hε)
    (by norm_num : (0 : ℝ) ≤ 2) (fun _ hw => weighted_le hg hε hw)
    (ball_subset_ball (by linarith) hx)

end
end SedenionicHopf.PatchVectors
