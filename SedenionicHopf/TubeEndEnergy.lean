import SedenionicHopf.Tube
import SedenionicHopf.GlobalOverlap
import SedenionicHopf.GaussianWindowNorms

/-!
# Bounded overlap of the packet endpoint energies
-/

namespace SedenionicHopf.TubeEndEnergy

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Tube PatchVectors
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {G : Source n → Source d} {T S R r ε B : ℝ}

def energy (T S r : ℝ) (G : Source n → Source d) (θ z : Source n) : ℝ :=
  let l := 1 + (S^2)⁻¹
  ∫ h in ball (center r l θ) 1, traceOverlap l (field T G) z (z-h)

theorem nonneg (T S r : ℝ) (G : Source n → Source d) (θ z : Source n) :
    0 ≤ energy T S r G θ z :=
  integral_nonneg fun _ => traceOverlap_nonneg _ _ _ _

theorem measurable (hg : Good T ε G) (hε : ε ≤ 1) (S r : ℝ) (θ : Source n) :
    Measurable (energy T S r G θ) := by
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical n) (BargmannInput.integrable hg hε)
  have hc := (continuous_traceOverlap (1+(S^2)⁻¹) hF).comp
    (continuous_fst.prodMk (continuous_fst.sub continuous_snd) :
      Continuous (fun p : Source n × Source n => (p.1,p.1-p.2)))
  exact (hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (ball (center r (1+(S^2)⁻¹) θ) 1))).measurable

/-- Squared extension constant for the trace density in dimension n. -/
def densityBound (n : ℕ) : ℝ := (2^n * 2)^2

theorem density_le (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z : Source n) :
    density (1+(S^2)⁻¹) (field T G) z ≤ densityBound n * Real.exp (-π * ‖z‖^2 / S^2) := by
  have he : ‖vector T S G z‖^2 = density (1+(S^2)⁻¹) (field T G) z := by
    rw [PatchMatrix.vector_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
      ← Real.exp_add, add_halves, density_eq, ProjectiveProjector.normSq_eq_euclidean_norm_sq]
    rfl
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_vector_le S hg hε z) 2).trans_eq ?_
  rw [mul_pow,damp,sq (Real.exp _),← Real.exp_add,
    show -π * ‖z‖^2 / (2*S^2) + -π * ‖z‖^2 / (2*S^2) = -π * ‖z‖^2 / S^2 by ring]
  exact mul_comm _ _

theorem density_uniform (hg : Good T ε G) (hε : ε ≤ 1) (S : ℝ) (z : Source n) :
    density (1+(S^2)⁻¹) (field T G) z ≤ densityBound n :=
  (density_le hg hε S z).trans <| mul_le_of_le_one_right (show 0 ≤ densityBound n from sq_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)))

theorem scale (hS : 1 ≤ S) : 1 ≤ 1+(S^2)⁻¹ ∧ 1+(S^2)⁻¹ ≤ 2 := by
  have hi := one_le_pow₀ hS (n := 2)
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith [inv_le_one_of_one_le₀ hi]⟩

/-- Integrability in the base point, independently of the center of the
displacement ball. The unshifted trace density supplies the Gaussian. -/
theorem integrable (hg : Good T ε G) (hε : ε ≤ 1) (hS : 1 ≤ S)
    (r : ℝ) (θ : Source n) : Integrable (energy T S r G θ) := by
  let l := 1+(S^2)⁻¹
  let U := ball (center r l θ) 1
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h := zero_lt_one.trans_le hS
  have hi := (GaussianWindowNorms.gaussian (n := n) (show 0 < S^2 by positivity)).1
  refine (hi.const_mul (volume.real U * (densityBound n)^2)).mono'
    (measurable hg hε S r θ).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (nonneg T S r G θ z)]
  unfold energy
  calc
    _ ≤ ∫ _h in U, (densityBound n)^2 * Real.exp (-π * ‖z‖^2 / S^2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => traceOverlap_nonneg _ _ _ _)
        (integrable_const _) (Eventually.of_forall fun w => ?_)
      have hd : 0 ≤ densityBound n := sq_nonneg _
      refine (traceOverlap_le l (field T G) z (z-w)).trans ?_
      exact (mul_le_mul (density_le hg hε S z) (density_uniform hg hε S (z-w))
        (density_nonneg _ _ _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_assoc]

private theorem localize {l : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r/l) (hr' : r/l ≤ 2*R)
    {θ h : Source n} (hθ : ‖θ‖ = 1) (hh : h ∈ ball (center r l θ) 1) :
    ‖h - center r l θ‖ ≤ 1 ∧ h ∈ ball (0 : Source n) (5*R) := by
  rw [mem_ball,dist_eq_norm] at hh
  refine ⟨hh.le, mem_ball_zero_iff.mpr ?_⟩
  have hb : ‖center r l θ‖ ≤ 2*R := by
    rw [center, norm_smul, (ComplexStructure.canonical n).norm_J, hθ, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hr]
    exact hr'
  have ht := norm_add_le (h-center r l θ) (center r l θ)
  rw [sub_add_cancel] at ht
  linarith only [hh,hb,ht,hR]

private theorem sum_bound {ι : Type} (s : Finset ι) (θ : ι → Source n)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) {l N : ℝ}
    (hR : 1 ≤ R) (hr : 0 ≤ r/l) (hr' : r/l ≤ 2*R)
    (hcount : ∀ y, ((s.filter fun i => ‖y - center r l (θ i)‖ ≤ 1).card : ℝ) ≤ N)
    (f : Source n → ℝ) (hfc : Continuous f) (hf : ∀ x, 0 ≤ f x) :
    (∑ i ∈ s, ∫ h in ball (center r l (θ i)) 1, f h) ≤
      N * ∫ h in ball (0 : Source n) (5*R), f h := by
  classical
  let U (i : ι) := ball (center r l (θ i)) 1
  let V := ball (0 : Source n) (5*R)
  have hi (x : Source n) (t : ℝ) : Integrable ((ball x t).indicator f) := by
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
  have hn := hcount h
  have hw : 0 ≤ V.indicator f h := Set.indicator_nonneg (fun x _ => hf x) _
  calc
    _ ≤ ∑ i ∈ s, if ‖h - center r l (θ i)‖ ≤ 1 then V.indicator f h else 0 := by
      refine Finset.sum_le_sum fun i hii => ?_
      by_cases hh : h ∈ U i
      · obtain ⟨ha,hb⟩ := localize hR hr hr' (hθ i hii) hh
        rw [Set.indicator_of_mem hh, if_pos (ha),
          Set.indicator_of_mem (show h ∈ V from hb)]
      · rw [Set.indicator_of_not_mem hh]
        split <;> simp [hw]
    _ = ((s.filter fun i => ‖h - center r l (θ i)‖ ≤ 1).card : ℝ) * V.indicator f h := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hw

private theorem reflect (q : Source n → ℝ) (z : Source n) (R : ℝ) :
    (∫ h in ball (0 : Source n) (5*R), q (z-h)) = ∫ w in ball z (5*R), q w := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self (μ := volume) ((ball z (5*R)).indicator q) z]
  apply integral_congr_ae
  filter_upwards with h
  have hh : z-h ∈ ball z (5*R) ↔ h ∈ ball (0 : Source n) (5*R) := by
    rw [mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel, mem_ball_zero_iff]
  by_cases ha : h ∈ ball (0 : Source n) (5*R)
  · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (hh.mpr ha)]
  · simp only [Set.indicator_of_not_mem ha, Set.indicator_of_not_mem (mt hh.mp ha)]

private theorem continuous_row (hg : Good T ε G) (hε : ε ≤ 1) (l : ℝ) (z : Source n) :
    Continuous (traceOverlap l (field T G) z) := by
  have hF : Continuous (field T G) :=
    BargmannLift.continuous_lift (ComplexStructure.canonical n) (BargmannInput.integrable hg hε)
  have hh := (continuous_traceOverlap l hF).comp
    (show Continuous (fun w : Source n => (z,w)) from continuous_const.prodMk continuous_id)
  simp only [Function.comp_def] at hh
  exact hh

/-- Pointwise Gaussian budget for all endpoints in a separated family.
The bound is uniform in the number of directions and the target dimension. -/
theorem endpoint34 (hn : 2 ≤ n) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source n)
      {d : ℕ} {G : Source n → Source d} {T S R r ε : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → R/2 ≤ r/(1+(S^2)⁻¹) → r ≤ 2*R →
      Chapter20Patch.Bounds T S R 5 B G →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ z, (∑ i ∈ s, energy T S r G (θ i) z) ≤ L * Real.exp (-π*‖z‖^2/S^2) := by
  obtain ⟨N,hN,hcount⟩ := HopfOverlap.endpoints hn
  have hd : 0 ≤ densityBound n := sq_nonneg _
  refine ⟨N*B*densityBound n+1, by positivity, ?_⟩
  intro ι s θ d G T S R r ε hg hε hS hR hr hr' hp hθ hsep z
  let l := 1+(S^2)⁻¹
  have hl : 1 ≤ l := (scale hS).1
  have hr0 : 0 ≤ r/l := le_trans (by linarith only [hR] : 0 ≤ R/2) hr
  have hr1 : r/l ≤ 2*R := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr
    exact hr'.trans (le_mul_of_one_le_right (by linarith only [hR]) hl)
  let q : Source n → ℝ := traceOverlap l (field T G) z
  have hq : Continuous q := continuous_row hg hε l z
  have hb : (∫ w in ball z (5*R), q w) ≤ B * (densityBound n * Real.exp (-π*‖z‖^2/S^2)) :=
    (GlobalOverlap.row hg hε hp z).trans (mul_le_mul_of_nonneg_left (density_le hg hε S z) hB)
  have ha := sum_bound s θ hθ hR hr0 hr1 (hcount hR hr hθ hsep) (fun h => q (z-h))
    (hq.comp (continuous_const.sub continuous_id)) (fun _ => traceOverlap_nonneg _ _ _ _)
  rw [reflect q z R] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left hb hN.le).trans ?_)
  linarith only [Real.exp_nonneg (-π*‖z‖^2/S^2)]

end
end SedenionicHopf.TubeEndEnergy
