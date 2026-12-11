import SedenionicHopf.TubeEndShift
import SedenionicHopf.TubeSum

/-!
# Main terms of the two packet estimates in (hopfpack39)

The first integral costs the total endpoint mass. In the second, the
square of the sum is taken after averaging each packet in its own direction.
The deconvolved field here precedes the Gaussian subtraction.
-/

namespace SedenionicHopf.TubeEndMain

open MeasureTheory Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Tube HopfCapChart TubeMass TubeKernelReconstruction TubeSumConvolution
open scoped Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

private theorem dominated {u v : Source n → ℝ} (hm : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (hv : Integrable v) (hu : ∀ x, u x ≤ v x) :
    Integrable u ∧ (∫ x, u x) ≤ ∫ x, v x := by
  have hi : Integrable u := hv.mono' hm.aestronglyMeasurable (Eventually.of_forall
    fun x => (Real.norm_of_nonneg (hn x)).trans_le (hu x))
  exact ⟨hi,integral_mono hi hv hu⟩

private theorem averaged {ι : Type} (s : Finset ι) (v p : ι → Source n → ℝ)
    (hm : ∀ i ∈ s, Measurable (v i)) (hn : ∀ i ∈ s, ∀ x, 0 ≤ v i x)
    {C X : ℝ} (hu : ∀ i ∈ s, ∀ x, v i x ≤ C * p i x)
    (hi : Integrable (fun x => (∑ i ∈ s, p i x)^2))
    (hx : (∫ x, (∑ i ∈ s, p i x)^2) ≤ X) :
    Integrable (fun x => (∑ i ∈ s, v i x)^2) ∧
    (∫ x, (∑ i ∈ s, v i x)^2) ≤ C^2 * X := by
  have hd (x) : (∑ i ∈ s, v i x)^2 ≤ C^2 * (∑ i ∈ s, p i x)^2 := by
    rw [← mul_pow, Finset.mul_sum]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i h => hn i h x)
      (Finset.sum_le_sum fun i h => hu i h x) _
  obtain ⟨hi',he⟩ := dominated ((Finset.measurable_sum _ hm).pow_const 2)
    (fun _ => sq_nonneg _) (hi.const_mul _) hd
  rw [integral_const_mul] at he
  exact ⟨hi',he.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))⟩

set_option maxHeartbeats 600000 in
/-- Finite-scale mass and averaged square bounds, with one constant for
all separated families of caps and all admissible multipliers. -/
theorem bound (hn : 2 ≤ n) {B M A : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source n)
      {d : ℕ} {G : Source n → Source d} {T S R r ε : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → R/2 ≤ r/(1+(S^2)⁻¹) → r ≤ 2*R →
      Chapter20Patch.Bounds T S R 5 B G →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ m : ι → Source n → ℂ, (∀ i ∈ s, Regular (Tube.order n) R r M A (θ i) (m i)) →
      let F := deconvolved (1+(S^2)⁻¹) (field T G)
      let u (i : ι) (x : Source n) := ‖wave F (m i) x‖^2
      let v (i : ι) := conv (tube R (θ i)) (u i)
      (∀ i ∈ s, Integrable (u i)) ∧ (∑ i ∈ s, ∫ x, u i x) ≤ K * S^(2*n) ∧
      Integrable (fun x => (∑ i ∈ s, v i x)^2) ∧
      (∫ x, (∑ i ∈ s, v i x)^2) ≤ K * S^(2*n) * R^(2*n-2) := by
  obtain ⟨L,hL,he⟩ := TubeEndEnergy.endpoint34 hn hB
  obtain ⟨C,hC,hshift⟩ := TubeEndShift.shift34 n hM hA
  obtain ⟨D,hD,hsum⟩ := TubeSum.bound hn hL.le
  refine ⟨max (C * mass n * L) (C^2 * D), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro ι s θ d G T S R r ε hg hε hS hR hr hr' hp hθ hsep m hm F u v
  let l := 1+(S^2)⁻¹
  let a (i) := TubeEndEnergy.energy T S r G (θ i)
  let p (i) := conv (profile R r l (θ i)) (a i)
  have hl : 1 ≤ l := (TubeEndEnergy.scale hS).1
  have hr₀ : 0 ≤ r :=
    (mul_nonneg (by linarith only [hR] : 0 ≤ R/2) (zero_le_one.trans hl)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le hl)).mp hr)
  have hRp := zero_lt_one.trans_le hR
  have hSp := zero_lt_one.trans_le hS
  have hF : Continuous F := continuous_D (zero_lt_one.trans_le hl) hg hε
  have hum (i) (h : i ∈ s) : Measurable (u i) :=
    ((continuous_wave hF (hm i h).1.continuous (TubeKernel.compact (hθ i h) (hm i h))).norm.pow 2).measurable
  have ham (i) (_ : i ∈ s) : Measurable (a i) := TubeEndEnergy.measurable hg hε S r _
  have han (i) (_ : i ∈ s) (x) : 0 ≤ a i x := TubeEndEnergy.nonneg _ _ _ _ _ _
  have hb := he s θ hg hε hS hR hr hr' hp hθ hsep
  have hd (i) (h : i ∈ s) (x) : u i x ≤ C * p i x ∧ v i x ≤ C * p i x :=
    hshift hg hε hS hR r (θ i) (hθ i h) _ (hm i h) x
  obtain ⟨hi,ht⟩ := TubeSumSquare.budget s a hS hL.le ham han hb
  have hj (i) (h : i ∈ s) : Integrable (u i) ∧ (∫ x, u i x) ≤ C * mass n * ∫ z, a i z := by
    obtain ⟨hq,hq'⟩ := profile_mass hR (hθ i h) r l
    obtain ⟨ht',htot⟩ := total hq (hi i h)
    obtain ⟨hui,hua⟩ := dominated (hum i h) (fun _ => sq_nonneg _) (ht'.const_mul C)
      (fun x => (hd i h x).1)
    refine ⟨hui,hua.trans ?_⟩
    rw [integral_const_mul,htot,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hC.le) (integral_nonneg (han i h))
  refine ⟨fun i h => (hj i h).1, ?_, ?_⟩
  · refine (Finset.sum_le_sum (fun i h => (hj i h).2)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (ht s (fun _ h => h)).2
      (mul_nonneg hC.le (mass_nonneg n))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨hpi,hpb⟩ := hsum s θ a hR hr₀ hr' hl hS hθ ham han hb
    have hvm (i) (h : i ∈ s) : Measurable (v i) :=
      TubeSumConvolution.measurable (continuous_tube hR _).measurable (hum i h)
    have hvn (i) (_ : i ∈ s) (x) : 0 ≤ v i x :=
      TubeSumConvolution.nonneg (tube_nonneg hR _) (fun _ => sq_nonneg _) x
    obtain ⟨hvi,hvb⟩ := averaged s v p hvm hvn (fun i h x => (hd i h x).2) hpi hpb
    refine ⟨hvi,hvb.trans ?_⟩
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end
end SedenionicHopf.TubeEndMain
