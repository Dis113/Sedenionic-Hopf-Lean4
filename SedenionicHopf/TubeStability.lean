import SedenionicHopf.TubeMass
import SedenionicHopf.TubeSumConvolution

/-!
# Stability of the averaged square estimate under a small total L² error
-/

namespace SedenionicHopf.TubeStability

open MeasureTheory EuclideanWirtinger Metric Tube
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n

local notation "L²" => Lp ℂ 2 (volume : Measure E)

open TubeSumConvolution

variable {R S N : ℝ} {s : Finset ι}

/-- The average B of the squared modulus of one packet. -/
def average (R : ℝ) (a : L²) (v : E) := conv (tube R v) (fun z => ‖a z‖ ^ 2)

theorem nonneg (hR : 1 ≤ R) (a : L²) (v x : E) : 0 ≤ average R a v x :=
  TubeSumConvolution.nonneg (Tube.tube_nonneg hR v) (fun _ => sq_nonneg _) x

theorem measurable (hR : 1 ≤ R) (a : L²) (v : E) : Measurable (average R a v) :=
  TubeSumConvolution.measurable (continuous_tube hR v).measurable
    ((Lp.stronglyMeasurable a).measurable.norm.pow_const 2)

private theorem weighted (hR : 1 ≤ R) (a : L²) (θ x : E) :
    Integrable fun z => tube R θ (x-z) * ‖a z‖^2 := by
  refine (Lp.memLp a).norm.integrable_sq.bdd_mul
    ((Tube.continuous_tube hR θ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable ⟨1,fun z => ?_⟩
  change ‖tube R θ (x-z)‖ ≤ 1
  rw [Real.norm_of_nonneg (Tube.tube_nonneg hR _ _)]
  exact Tube.tube_le hR _ _

private theorem comparison (hR : 1 ≤ R) {a b : L²} {u : E → ℂ}
    (hb : ⇑b =ᵐ[volume] u) (θ x : E) :
    average R a θ x ≤ 2 * (conv (tube R θ) (fun z => ‖u z‖^2) x +
      average R (b-a) θ x) := by
  have he : conv (tube R θ) (fun z => ‖u z‖^2) x = average R b θ x := by
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    rw [hz]
  rw [he]
  unfold average conv
  rw [← integral_add (weighted hR b θ x) (weighted hR (b-a) θ x),← integral_const_mul]
  refine integral_mono_ae (weighted hR a θ x)
    (((weighted hR b θ x).add (weighted hR (b-a) θ x)).const_mul _) ?_
  filter_upwards [Lp.coeFn_sub b a] with z hz
  rw [hz,Pi.sub_apply,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Tube.tube_nonneg hR _ _)
  have h := norm_sub_le (b z) (b z - a z)
  rw [sub_sub_cancel] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le

/-- The tube kernel has supremum at most one and bounded mass.
Consequently the error sum is uniformly bounded in L¹ and L∞. -/
private theorem error {θ : ι → Source n} (hR : 1 ≤ R) (hS : 0 < S) (hN : 0 ≤ N)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hc : (s.card : ℝ) ≤ N * S^2)
    {a : ι → L²} (ha : ∀ i ∈ s, (∫ x, ‖a i x‖^2) ≤ (S^2)⁻¹) :
    Integrable (fun x => (∑ i ∈ s, average R (a i) (θ i) x)^2) ∧
      (∫ x, (∑ i ∈ s, average R (a i) (θ i) x)^2) ≤ N * (TubeMass.mass n * N) := by
  have hn : (∑ i ∈ s, (S^2)⁻¹) ≤ N := by
    rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr hc
  have hi (i : ι) (ht : i ∈ s) := TubeSumConvolution.total (TubeMass.bound hR (hθ i ht)).1
    (Lp.memLp (a i)).norm.integrable_sq
  let G (x : Source n) := ∑ i ∈ s, average R (a i) (θ i) x
  have hG : Integrable G := integrable_finset_sum s fun i ht => (hi i ht).1
  have h0 (x) : 0 ≤ G x := Finset.sum_nonneg fun _ _ => nonneg hR _ _ _
  have hb (x) : G x ≤ N := by
    refine le_trans (Finset.sum_le_sum ?_) hn
    intro i ht
    have h := upper (Lp.memLp (a i)).norm.integrable_sq (fun _ => sq_nonneg _)
      (Tube.tube_le hR (θ i)) (Tube.tube_nonneg hR (θ i)) x
    rw [one_mul] at h
    exact h.trans (ha i ht)
  have hm : (∫ x, G x) ≤ TubeMass.mass n * N := by
    unfold G average
    rw [integral_finset_sum s (fun i ht => (hi i ht).1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (TubeMass.mass_nonneg n))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i ht => ?_
    rw [(hi i ht).2]
    exact mul_le_mul (TubeMass.bound hR (hθ i ht)).2 (ha i ht)
      (integral_nonneg fun _ => sq_nonneg _) (TubeMass.mass_nonneg n)
  have hle (x) : G x ^ 2 ≤ N * G x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb x) (h0 x)
  have hgm : Measurable G := Finset.measurable_sum _ (fun i _ => measurable hR _ _)
  have hj := (hG.const_mul N).mono' (hgm.pow_const (2:ℕ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨hj,(integral_mono hj (hG.const_mul N) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hN

/-- The square of the total Gaussian error costs at most a constant times
the square of the number of caps, which fits in the target bound for S ≥ R. -/
theorem stable {θ : ι → Source n} (hn : 2 ≤ n) {C K : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (hRS : R ≤ S)
    {a b : ι → L²} {u : ι → E → ℂ}
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hc : (s.card : ℝ) ≤ K * R^(2*n-1))
    (hb : ∀ i ∈ s, ⇑(b i) =ᵐ[volume] u i)
    (hdiff : ∀ i ∈ s, (∫ x, ‖(b i - a i) x‖^2) ≤ (S^2)⁻¹)
    (hmain : Integrable (fun x => (∑ i ∈ s, conv (tube R (θ i)) (fun z => ‖u i z‖^2) x)^2))
    (hmain' : (∫ x, (∑ i ∈ s, conv (tube R (θ i)) (fun z => ‖u i z‖^2) x)^2) ≤
      C * S^(2*n) * R^(2*n-2)) :
    Integrable (fun x => (∑ i ∈ s, average R (a i) (θ i) x)^2) ∧
    (∫ x, (∑ i ∈ s, average R (a i) (θ i) x)^2) ≤
      8 * (C + K * (TubeMass.mass n * K)) * S^(2*n) * R^(2*n-2) := by
  have hr := zero_lt_one.trans_le hR
  have hs := hR.trans hRS
  have hp := zero_lt_one.trans_le hs
  have hm := TubeMass.mass_nonneg n
  let U (x : Source n) := ∑ i ∈ s, conv (tube R (θ i)) (fun z => ‖u i z‖^2) x
  let F (x : Source n) := ∑ i ∈ s, average R (a i) (θ i) x
  let G (x : Source n) := ∑ i ∈ s, average R (b i - a i) (θ i) x
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ => measurable hR _ _)
  have hF0 (x) : 0 ≤ F x := Finset.sum_nonneg (fun _ _ => nonneg hR _ _ _)
  have hcomp (x) : F x ≤ 2 * (U x + G x) := by
    unfold U F G
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i h => comparison hR (hb i h) (θ i) x)
  have hcard := hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2) hs))
  obtain ⟨hG,hG'⟩ := error hR hp (by positivity) hθ hcard
    (a := fun i => b i - a i) hdiff
  have hi : Integrable (fun x => 8 * (U x^2 + G x^2)) :=
    (hmain.add hG).const_mul _
  have hle (x) : F x ^ 2 ≤ 8 * (U x ^ 2 + G x ^ 2) := by
    refine (pow_le_pow_left₀ (hF0 x) (hcomp x) 2).trans ?_
    rw [mul_pow]
    linarith only [show (U x + G x)^2 ≤ 2*(U x^2 + G x^2) from add_sq_le]
  have hj := hi.mono' (hF.pow_const (2:ℕ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨hj,(integral_mono hj hi hle).trans ?_⟩
  rw [integral_const_mul, integral_add hmain hG]
  have hg : (∫ x, G x ^ 2) ≤ K * (TubeMass.mass n * K) * S^(2*n) * R^(2*n-2) := by
    refine hG'.trans ?_
    have hh := pow_le_pow_left₀ hr.le hRS (2*n)
    calc
      _ = K * (TubeMass.mass n * K) * R^(2*n) * R^(2*n-2) := by
        rw [show R^(2*n) = R^(2*n-2) * R^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)],
          show R^(2*n-1) = R^(2*n-2) * R by rw [← pow_succ]; congr 1; omega]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
        (by positivity)
  change (∫ x, U x ^ 2) ≤ C * S^(2*n) * R^(2*n-2) at hmain'
  linarith only [hmain',hg]

end
end SedenionicHopf.TubeStability
