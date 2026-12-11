import SedenionicHopf.Chapter20Packet
import SedenionicHopf.OuterTail
import SedenionicHopf.OuterTreeCombine

/-!
# Stability of the averaged square estimate under a small total L² error
-/

namespace SedenionicHopf.DampTubes

open MeasureTheory EuclideanWirtinger Metric Packet
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

local notation "L²" => Lp ℂ 2 (volume : Measure E)

open PacketConvolution OuterTail

variable {R S N : ℝ} {s : Finset E}

private theorem weighted (hR : 1 ≤ R) (a : L²) (θ x : E) :
    Integrable fun z => tube R θ (x-z) * ‖a z‖^2 := by
  refine (Lp.memLp a).norm.integrable_sq.bdd_mul
    ((PacketTube.continuous_tube hR θ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable ⟨1,fun z => ?_⟩
  change ‖tube R θ (x-z)‖ ≤ 1
  rw [Real.norm_of_nonneg (PacketTube.tube_nonneg hR _ _)]
  exact PacketTube.tube_le hR _ _

private theorem comparison (hR : 1 ≤ R) {a b : L²} {u : E → ℂ}
    (hb : ⇑b =ᵐ[volume] u) (θ x : E) :
    tubeEnergy R a θ x ≤ 2 * (conv (tube R θ) (fun z => ‖u z‖^2) x +
      tubeEnergy R (b-a) θ x) := by
  have he : conv (tube R θ) (fun z => ‖u z‖^2) x = tubeEnergy R b θ x := by
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    rw [hz]
  rw [he]
  unfold tubeEnergy conv
  rw [← integral_add (weighted hR b θ x) (weighted hR (b-a) θ x),← integral_const_mul]
  refine integral_mono_ae (weighted hR a θ x)
    (((weighted hR b θ x).add (weighted hR (b-a) θ x)).const_mul _) ?_
  filter_upwards [Lp.coeFn_sub b a] with z hz
  rw [hz,Pi.sub_apply,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (PacketTube.tube_nonneg hR _ _)
  have h := norm_sub_le (b z) (b z - a z)
  rw [sub_sub_cancel] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le

/-- The tube kernel has supremum at most one and bounded mass.
Consequently the error sum is uniformly bounded in L¹ and L∞. -/
private theorem error (hR : 1 ≤ R) (hS : 0 < S) (hN : 0 ≤ N)
    (hθ : ∀ θ ∈ s, ‖θ‖ = 1) (hc : (s.card : ℝ) ≤ N * S^2)
    {a : E → L²} (ha : ∀ θ ∈ s, (∫ x, ‖a θ x‖^2) ≤ (S^2)⁻¹) :
    Integrable (fun x => (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ∧
      (∫ x, (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ≤ N * (PacketTube.mass * N) := by
  have hn : (∑ θ ∈ s, (S^2)⁻¹) ≤ N := by
    rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr hc
  have hi θ (ht : θ ∈ s) := total (PacketTube.bound hR (hθ θ ht)).1
    (Lp.memLp (a θ)).norm.integrable_sq
  let G (x : E) := ∑ θ ∈ s, tubeEnergy R (a θ) θ x
  have hG : Integrable G := integrable_finset_sum s fun θ ht => (hi θ ht).1
  have h0 (x) : 0 ≤ G x := Finset.sum_nonneg fun _ _ => tube_nonneg hR _ _ _
  have hb (x) : G x ≤ N := by
    refine le_trans (Finset.sum_le_sum ?_) hn
    intro θ ht
    have h := upper (Lp.memLp (a θ)).norm.integrable_sq (fun _ => sq_nonneg _)
      (PacketTube.tube_le hR θ) (PacketTube.tube_nonneg hR θ) x
    rw [one_mul] at h
    exact h.trans (ha θ ht)
  have hm : (∫ x, G x) ≤ PacketTube.mass * N := by
    unfold G tubeEnergy
    rw [integral_finset_sum s (fun θ ht => (hi θ ht).1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn PacketTube.mass_nonneg)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun θ ht => ?_
    rw [(hi θ ht).2]
    exact mul_le_mul (PacketTube.bound hR (hθ θ ht)).2 (ha θ ht)
      (integral_nonneg fun _ => sq_nonneg _) PacketTube.mass_nonneg
  have hle (x) : G x ^ 2 ≤ N * G x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb x) (h0 x)
  have hgm : Measurable G := Finset.measurable_sum _ (fun θ _ => tube_measurable hR _ _)
  have hj := (hG.const_mul N).mono' (hgm.pow_const (2:ℕ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨hj,(integral_mono hj (hG.const_mul N) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hN

/-- The sum of the squared tube averages is stable even if the main
packets are supplied as pointwise representatives. -/
theorem stable {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {R S : ℝ} {s : Finset E} {a b : E → L²} {u : E → E → ℂ},
      1 ≤ R → 10 ≤ S → R ≤ S^2 →
      (∀ θ ∈ s, ‖θ‖ = 1) →
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) →
      (∀ θ ∈ s, ⇑(b θ) =ᵐ[volume] u θ) →
      (∀ θ ∈ s, (∫ x, ‖(b θ - a θ) x‖^2) ≤ (S^2)⁻¹) →
      Chapter20Packet.Estimates C S R s u (tube R) →
      Integrable (fun x => (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ∧
      (∫ x, (∑ θ ∈ s, tubeEnergy R (a θ) θ x)^2) ≤ D * (S^2/2) * Real.log (2*R) := by
  obtain ⟨N,hN,hn⟩ := OuterTree.card_le (show (0:ℝ) < 1 by norm_num)
  have hm := PacketTube.mass_nonneg
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let K := N * (PacketTube.mass*N)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨8*C + 8*K/Real.log 2,by positivity,?_⟩
  intro R S s a b u hR hS hRS hθ hsep hb hdiff h
  let U (x : E) := ∑ θ ∈ s, conv (tube R θ) (fun z => ‖u θ z‖^2) x
  let F (x : E) := ∑ θ ∈ s, tubeEnergy R (a θ) θ x
  let G (x : E) := ∑ θ ∈ s, tubeEnergy R (b θ - a θ) θ x
  have hF : Measurable F := Finset.measurable_sum _ (fun θ _ => tube_measurable hR _ _)
  have hF0 (x) : 0 ≤ F x := Finset.sum_nonneg (fun _ _ => tube_nonneg hR _ _ _)
  have hcomp (x) : F x ≤ 2 * (U x + G x) := by
    unfold U F G
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun θ h => comparison hR (hb θ h) θ x)
  have hmain : Integrable (fun x => U x ^ 2) := h.2.2.2.2.1
  have hmain' : (∫ x, U x ^ 2) ≤ C*(S^2/2)*Real.log (2*R) := h.2.2.2.2.2.2.2
  have hcard := (hn hR s id hθ hsep).trans (mul_le_mul_of_nonneg_left hRS hN.le)
  obtain ⟨hG,hG'⟩ := error hR (show 0 < S by linarith) hN.le hθ hcard
    (a := fun θ => b θ - a θ) hdiff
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
  have hscale : Real.log 2 ≤ (S^2/2) * Real.log (2*R) := by
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*R)
    exact hlog.trans (le_mul_of_one_le_left (hl.le.trans hlog) (by nlinarith))
  have hw : 8 * K ≤ 8 * K / Real.log 2 * (S^2/2 * Real.log (2*R)) :=
    (div_mul_cancel₀ (8*K) hl.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hscale (by positivity))
  change (∫ x, G x ^ 2) ≤ K at hG'
  linarith only [hmain',hG',hw]

end
end SedenionicHopf.DampTubes
