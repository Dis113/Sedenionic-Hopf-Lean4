import SedenionicHopf.DualGaussian
import SedenionicHopf.DualRadial

/-!
# Integrating the derivative majorant for the dual kernel

In endpoint frequency coordinates the h-dependence is a translation of
a fixed Gaussian. Its mass is exactly 4ⁿ, leaving the radial shell integral.
-/

namespace SedenionicHopf.DualEnvelope

open MeasureTheory Metric Filter EuclideanWirtinger DualGaussian
open scoped Real InnerProductSpace FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n m k : ℕ} {R lam : ℝ}

def shell (R lam : ℝ) (ξ : Source n) : ℝ :=
  Real.exp (-|R ^ 2 - ‖ξ‖ ^ 2 / lam ^ 2|)

def envelope (R lam : ℝ) (h ξ : Source n) : ℝ :=
  shell R lam ξ * Real.exp (-π * ‖h + center lam ξ‖ ^ 2 / 4)

theorem nonneg (R lam : ℝ) (h ξ : Source n) : 0 ≤ envelope R lam h ξ :=
  mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem slice {n : ℕ} (hs : Integrable (shell (n := n) R lam)) (h : Source n) :
    Integrable (envelope R lam h) := by
  have hc : Continuous (envelope R lam h) := by
    unfold envelope shell center
    fun_prop
  refine hs.mono' hc.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (nonneg R lam h ξ)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (by norm_num)))

theorem total (hs : Integrable (shell (n := n) R lam)) :
    Integrable (fun h : Source n => ∫ ξ, envelope R lam h ξ) ∧
    (∫ h : Source n, ∫ ξ, envelope R lam h ξ) = (∫ ξ : Source n, shell R lam ξ) * 4 ^ n := by
  obtain ⟨hi,hm⟩ := GaussianWindowNorms.gaussian (n := n) (by norm_num : (0 : ℝ) < 4)
  have hc : Measurable (center (n := n) lam) :=
    (continuous_const.smul (ComplexStructure.canonical n).J.continuous).measurable
  have ht : MeasurePreserving (fun p : Source n × Source n => (p.1, p.2 + center lam p.1))
      ((volume : Measure (Source n)).prod volume) ((volume : Measure (Source n)).prod volume) :=
    (MeasurePreserving.id volume).skew_product (measurable_snd.add (hc.comp measurable_fst))
      (Eventually.of_forall (fun ξ => map_add_right_eq_self volume (center lam ξ)))
  have hp : Integrable (fun p : Source n × Source n => envelope R lam p.2 p.1)
      (volume.prod volume) :=
    (ht.integrable_comp (hs.mul_prod hi).aestronglyMeasurable).2 (hs.mul_prod hi)
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun ξ h : Source n => envelope R lam h ξ) hp,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold envelope
  rw [integral_const_mul, integral_add_right_eq_self (μ := volume)
    (fun h : Source n => Real.exp (-π * ‖h‖ ^ 2 / 4)) (center lam ξ), hm]

/-- The same constant controls all widths and all radii of interest. -/
theorem mass (n : ℕ) [NeZero n] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {R lam : ℝ}, 1 ≤ R → 1 ≤ lam → lam ≤ 2 →
      (∀ h : Source n, Integrable (envelope R lam h)) ∧
      Integrable (fun h : Source n => ∫ ξ, envelope R lam h ξ) ∧
      (∫ h : Source n, ∫ ξ, envelope R lam h ξ) ≤ A * R ^ (2 * n - 2) := by
  obtain ⟨C,hC,hc⟩ := DualRadial.mass n
  refine ⟨C * 4 ^ n, by positivity, ?_⟩
  intro R lam hr hl hu
  obtain ⟨hi,hb⟩ := hc hr hl hu
  obtain ⟨ht,he⟩ := total (n := n) (R := R) (lam := lam) hi
  refine ⟨slice hi,ht,he.trans_le ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end
end SedenionicHopf.DualEnvelope
