import SedenionicHopf.SlopeIntegral
import SedenionicHopf.WindowBand

/-!
# Spectral mass and concentration on the expanded annulus

The density is used with volume restricted to the annulus. Its total
mass is the normalized energy of the actual Bargmann trace. The
truncated second moment controls every smaller open frequency band.
-/

namespace SedenionicHopf.ConcentrationDensity

open MeasureTheory EuclideanWirtinger BargmannLinearization BargmannInput
  WindowBand SlopeIntegral Filter
open scoped Real FourierTransform Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T S R E ε : ℝ} {G : Source n → Source d}

/-- The density of ν relative to volume restricted to the expanded annulus. -/
def density (T S E : ℝ) (G : Source n → Source d) (ξ : Source n) : ℝ :=
  π ^ 2 / E ^ 2 * ((S ^ 2 / 2) ^ n)⁻¹ *
    (‖ξ‖ ^ 4 * ‖𝓕 (fun x => (traceDensity T S G x : ℂ)) ξ‖ ^ 2)

theorem density_nonneg (T S E : ℝ) (G : Source n → Source d) (ξ : Source n) :
    0 ≤ density T S E G ξ := by unfold density; positivity

def weight (z : ℝ) (ξ : Source n) : ℝ := min 1 ((‖ξ‖ ^ 2 - z) ^ 2)

def total (T S R E : ℝ) (G : Source n → Source d) : ℝ :=
  ∫ ξ in annulus S R, density T S E G ξ

def defect (T S R E z : ℝ) (G : Source n → Source d) : ℝ :=
  ∫ ξ in annulus S R, weight z ξ * density T S E G ξ

def band (T S R E z η : ℝ) (G : Source n → Source d) : ℝ :=
  ∫ ξ in annulus S R ∩ {ξ : Source n | |‖ξ‖ ^ 2 - z| < η}, density T S E G ξ

theorem total_eq (T S R E : ℝ) (G : Source n → Source d) :
    total T S R E G = π ^ 2 / E ^ 2 * energy T S R G := by
  unfold total density
  rw [integral_const_mul, mul_assoc]
  rfl

theorem integrable (hT : 0 < T) (hg : Good T ε G) (hε : ε ≤ 1) :
    IntegrableOn (density T S E G) (annulus S R) :=
  (integrable_energy (S := S) (R := R) hT hg hε).const_mul _

theorem integrable_weight (z : ℝ)
    (hi : IntegrableOn (density T S E G) (annulus S R)) :
    IntegrableOn (fun ξ => weight z ξ * density T S E G ξ) (annulus S R) := by
  have hc : Continuous (weight (n := n) z) := by unfold weight; fun_prop
  apply Integrable.bdd_mul hi hc.aestronglyMeasurable
  refine ⟨1,fun ξ => ?_⟩
  rw [Real.norm_of_nonneg (show 0 ≤ weight z ξ by unfold weight; positivity)]
  exact min_le_left _ _

theorem defect_nonneg (T S R E z : ℝ) (G : Source n → Source d) :
    0 ≤ defect T S R E z G :=
  integral_nonneg fun _ => mul_nonneg (le_min zero_le_one (sq_nonneg _)) (density_nonneg _ _ _ _ _)

/-- Chebyshev's bound, including the boundary of the open band. -/
theorem band_error {z η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hi : IntegrableOn (density T S E G) (annulus S R)) :
    |band T S R E z η G - 1| ≤
      (|total T S R E G - 1| + defect T S R E z G) / η ^ 2 := by
  let A := annulus (n := n) S R
  let J := {ξ : Source n | |‖ξ‖ ^ 2 - z| < η}
  let g := density T S E G
  have hm : MeasurableSet J := isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have hj : IntegrableOn g (A \ J) := hi.mono_set Set.diff_subset
  have hsplit : total T S R E G = band T S R E z η G + ∫ ξ in A \ J, g ξ := by
    rw [total, band]
    exact (integral_inter_add_diff hm hi).symm
  have hn : 0 ≤ ∫ ξ in A \ J, g ξ := integral_nonneg (density_nonneg _ _ _ _)
  have htail : η ^ 2 * (∫ ξ in A \ J, g ξ) ≤ defect T S R E z G := by
    have hw := integrable_weight z hi
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set hw (Eventually.of_forall fun ξ =>
      mul_nonneg (le_min zero_le_one (sq_nonneg _)) (density_nonneg _ _ _ _ ξ))
      (Eventually.of_forall (Set.diff_subset (t := J))))
    apply setIntegral_mono_on (hj.const_mul _) (hw.mono_set Set.diff_subset)
      ((WindowBand.measurable n S R).diff hm)
    intro ξ hξ
    have hx : η ≤ |‖ξ‖ ^ 2 - z| := le_of_not_gt hξ.2
    apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _ _ _ _)
    exact le_min (pow_le_one₀ hη.le hη') ((pow_le_pow_left₀ hη.le hx 2).trans_eq (sq_abs _))
  have he : band T S R E z η G - 1 = (total T S R E G - 1) - ∫ ξ in A \ J, g ξ := by
    rw [hsplit]; ring
  rw [he, le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg η)).trans ?_
  rw [abs_of_nonneg hn, mul_add]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hη.le hη')) htail

end
end SedenionicHopf.ConcentrationDensity
