import SedenionicHopf.Packet
import SedenionicHopf.PacketPacking
import SedenionicHopf.GlobalOverlap
import SedenionicHopf.GaussianWindowNorms

/-!
# Bounded overlap of the packet endpoint energies
-/

namespace SedenionicHopf.PacketEndpoint

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PatchVectors
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {G : Source 1 → Source d} {T S R r ε B c : ℝ}

def energy (T S r : ℝ) (G : Source 1 → Source d) (θ z : Source 1) : ℝ :=
  let l := 1 + (S^2)⁻¹
  ∫ h in ball (center r l θ) 1, traceOverlap l (field T G) z (z-h)

theorem nonneg (T S r : ℝ) (G : Source 1 → Source d) (θ z : Source 1) :
    0 ≤ energy T S r G θ z :=
  integral_nonneg fun _ => traceOverlap_nonneg _ _ _ _

theorem measurable (hg : Good T ε G) (hε : ε ≤ 1) (S r : ℝ) (θ : Source 1) :
    Measurable (energy T S r G θ) := by
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical 1) (BargmannInput.integrable hg hε)
  have hc := (continuous_traceOverlap (1+(S^2)⁻¹) hF).comp
    (continuous_fst.prodMk (continuous_fst.sub continuous_snd) :
      Continuous (fun p : Source 1 × Source 1 => (p.1,p.1-p.2)))
  exact (hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (ball (center r (1+(S^2)⁻¹) θ) 1))).measurable

theorem density_le (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z : Source 1) :
    density (1+(S^2)⁻¹) (field T G) z ≤ 16 * Real.exp (-π * ‖z‖^2 / S^2) := by
  have he : ‖vector T S G z‖^2 = density (1+(S^2)⁻¹) (field T G) z := by
    rw [PatchMatrix.vector_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
      ← Real.exp_add, add_halves, density_eq, ProjectiveProjector.normSq_eq_euclidean_norm_sq]
    rfl
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_vector_le S hg hε z) 2).trans_eq ?_
  rw [mul_pow,damp,sq (Real.exp _),← Real.exp_add,
    show -π * ‖z‖^2 / (2*S^2) + -π * ‖z‖^2 / (2*S^2) = -π * ‖z‖^2 / S^2 by ring]
  ring

theorem density_uniform (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z : Source 1) :
    density (1+(S^2)⁻¹) (field T G) z ≤ 16 :=
  (density_le hg hε S z).trans <| mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)))

theorem scale (hS : 1 ≤ S) : 1 ≤ 1+(S^2)⁻¹ ∧ 1+(S^2)⁻¹ ≤ 2 := by
  have hi := one_le_pow₀ hS (n := 2)
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith [inv_le_one_of_one_le₀ hi]⟩

private theorem localize {l : ℝ} (hl : 1 ≤ l) (hu : l ≤ 2) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hr' : r ≤ 2*R) {θ h : Source 1} (hθ : ‖θ‖ = 1)
    (hh : h ∈ ball (center r l θ) 1) :
    ‖r • θ - l • J h‖ ≤ 2 ∧ h ∈ ball (0 : Source 1) (5*R) := by
  have hp := zero_lt_one.trans_le hl
  rw [mem_ball,dist_eq_norm] at hh
  have he : l • J (center r l θ) = r • θ := by
    rw [center, map_smul, ComplexStructure.J_sq, smul_neg, neg_smul, neg_neg,
      smul_smul, mul_div_cancel₀ _ hp.ne']
  constructor
  · rw [← he, ← smul_sub, ← map_sub, norm_smul, J.norm_map, Real.norm_of_nonneg hp.le,
      norm_sub_rev]
    exact (mul_le_of_le_one_right hp.le hh.le).trans hu
  · rw [mem_ball_zero_iff]
    have hb : ‖center r l θ‖ ≤ 2*R := by
      rw [center, norm_smul, J.norm_map, hθ, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hr hp.le)]
      exact (div_le_self hr hl).trans hr'
    have ht := norm_add_le (h-center r l θ) (center r l θ)
    rw [sub_add_cancel] at ht
    linarith only [hh,hb,ht,hR]

private theorem sum_bound {ι : Type} (s : Finset ι) (θ : ι → Source 1)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) {l N : ℝ} (hl : 1 ≤ l) (hu : l ≤ 2)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (hr' : r ≤ 2*R)
    (hcount : ∀ y, ((s.filter fun i => ‖r • θ i - y‖ ≤ 2).card : ℝ) ≤ N)
    (f : Source 1 → ℝ) (hfc : Continuous f) (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ s, ∫ h in ball (center r l (θ i)) 1, f h) ≤
      N * ∫ h in ball (0 : Source 1) (5*R), f h := by
  classical
  let U (i : ι) := ball (center r l (θ i)) 1
  let V := ball (0 : Source 1) (5*R)
  have hi (x : Source 1) (t : ℝ) : Integrable ((ball x t).indicator f) := by
    have ha : IntegrableOn f (closedBall x t) :=
      hfc.continuousOn.integrableOn_compact (isCompact_closedBall x t)
    exact (ha.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hu' (i : ι) (_ : i ∈ s) : Integrable ((U i).indicator f) := hi _ _
  have hv : Integrable (V.indicator f) := hi _ _
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finset_sum s hu', ← integral_const_mul]
  apply integral_mono (integrable_finset_sum s hu') (hv.const_mul N)
  intro h
  change (∑ i ∈ s, (U i).indicator f h) ≤ N * V.indicator f h
  have hn := hcount (l • J h)
  have hw : 0 ≤ V.indicator f h := Set.indicator_nonneg (fun x _ => hf x) _
  calc
    _ ≤ ∑ i ∈ s, if ‖r • θ i - l • J h‖ ≤ 2 then V.indicator f h else 0 := by
      refine Finset.sum_le_sum fun i hii => ?_
      by_cases hh : h ∈ U i
      · obtain ⟨ha,hb⟩ := localize hl hu hR hr hr' (hθ i hii) hh
        rw [Set.indicator_of_mem hh, if_pos (ha),
          Set.indicator_of_mem (show h ∈ V from hb)]
      · rw [Set.indicator_of_not_mem hh]
        split <;> simp [hw]
    _ = ((s.filter fun i => ‖r • θ i - l • J h‖ ≤ 2).card : ℝ) * V.indicator f h := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hw

private theorem reflect (q : Source 1 → ℝ) (z : Source 1) (R : ℝ) :
    (∫ h in ball (0 : Source 1) (5*R), q (z-h)) = ∫ w in ball z (5*R), q w := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self (μ := volume) ((ball z (5*R)).indicator q) z]
  apply integral_congr_ae
  filter_upwards with h
  have hh : z-h ∈ ball z (5*R) ↔ h ∈ ball (0 : Source 1) (5*R) := by
    rw [mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel, mem_ball_zero_iff]
  by_cases ha : h ∈ ball (0 : Source 1) (5*R)
  · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (hh.mpr ha)]
  · simp only [Set.indicator_of_not_mem ha, Set.indicator_of_not_mem (mt hh.mp ha)]

private theorem transfer {ι : Type} (s : Finset ι) (θ : ι → Source 1)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) {l N b : ℝ} (hl : 1 ≤ l) (hu : l ≤ 2)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hN : 0 < N)
    (hcount : ∀ y, ((s.filter fun i => ‖r • θ i - y‖ ≤ 2).card : ℝ) ≤ N)
    (z : Source 1) (q : Source 1 → ℝ) (hfc : Continuous q) (hf : ∀ x, 0 ≤ q x)
    (hb : (∫ w in ball z (5*R), q w) ≤ B * (16*b)) (hb0 : 0 ≤ b) :
    (∑ i ∈ s, ∫ h in ball (center r l (θ i)) 1, q (z-h)) ≤ (N*B*16+1)*b := by
  have ha := sum_bound s θ hθ hl hu hR hr hr' hcount (fun h => q (z-h))
    (hfc.comp (continuous_const.sub continuous_id)) (fun _ => hf _)
  rw [reflect q z R] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left hb hN.le).trans ?_)
  linarith only [hb0]

private theorem continuous_row (hg : Good T ε G) (hε : ε ≤ 1) (l : ℝ) (z : Source 1) :
    Continuous (traceOverlap l (field T G) z) := by
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical 1) (BargmannInput.integrable hg hε)
  have hh := (continuous_traceOverlap l hF).comp
    (show Continuous (fun w : Source 1 => (z,w)) from continuous_const.prodMk continuous_id)
  simp only [Function.comp_def] at hh
  exact hh

private theorem endpoint_aux {ι : Type} (s : Finset ι) (θ : ι → Source 1)
    (hB : 0 ≤ B) (hg : Good T ε G) (hε : ε ≤ 1) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hp : Chapter20Patch.Bounds T S R 5 B G)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) {N : ℝ} (hN : 0 < N)
    (hpacking : ∀ y, ((s.filter fun i => ‖r • θ i - y‖ ≤ 2).card : ℝ) ≤ N) (z : Source 1) :
    (∑ i ∈ s, energy T S r G (θ i) z) ≤ (N*B*16+1) * Real.exp (-π*‖z‖^2/S^2) := by
  let l := 1+(S^2)⁻¹
  let q : Source 1 → ℝ := traceOverlap l (field T G) z
  have hq : Continuous q := continuous_row hg hε l z
  have hb : (∫ w in ball z (5*R), q w) ≤ B * (16 * Real.exp (-π*‖z‖^2/S^2)) :=
    (GlobalOverlap.row hg hε hp z).trans (mul_le_mul_of_nonneg_left (density_le hg hε S z) hB)
  unfold energy
  exact transfer (B := B) (b := Real.exp (-π*‖z‖^2/S^2)) (l := l) (N := N)
    s θ hθ (scale hS).1 (scale hS).2 hR hr hr' hN hpacking z q hq
    (traceOverlap_nonneg l (field T G) z) hb (Real.exp_nonneg _)

/-- Pointwise endpoint estimate, including the Gaussian tail. -/
theorem endpoint34 (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1)
      {d : ℕ} {G : Source 1 → Source d} {T S R r ε : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → 0 ≤ r → r ≤ 2*R →
      Chapter20Patch.Bounds T S R 5 B G →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ ‖r • θ i - r • θ j‖) →
      ∀ z, (∑ i ∈ s, energy T S r G (θ i) z) ≤ L * Real.exp (-π*‖z‖^2/S^2) := by
  obtain ⟨N,hN,hcount⟩ := PacketPacking.bound hc 2
  refine ⟨N*B*16+1, add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hN.le hB) (by norm_num)) zero_lt_one, ?_⟩
  intro ι s θ d G T S R r ε hg hε hS hR hr hr' hp hθ hsep z
  exact endpoint_aux s θ hB hg hε hS hR hr hr' hp hθ hN
    (hcount s (fun i => r • θ i) hsep) z

end
end SedenionicHopf.PacketEndpoint
