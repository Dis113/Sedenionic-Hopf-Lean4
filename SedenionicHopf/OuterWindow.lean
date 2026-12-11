import SedenionicHopf.Packet
import SedenionicHopf.PatchWeight

/-!
# Normalized planar translates for Lemma 20.18
-/

namespace SedenionicHopf.OuterWindow

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  PatchWeight
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The first coordinate is a center y, the second the spatial point x. -/
def gamma (R : ℝ) : Measure (Source 1) :=
  ENNReal.ofReal ((R^2)⁻¹) • volume

instance gamma_finite (R : ℝ) : SFinite (gamma R) := by unfold gamma; infer_instance

def plane (R : ℝ) : Measure (Source 1 × Source 1) := (gamma R).prod volume

def scaled (R : ℝ) (y x : Source 1) : Source 1 := R⁻¹ • (x-y)

def bracket (R : ℝ) (y x : Source 1) : ℝ := 1 + ‖x-y‖ / R

def decay (z : Source 1) : ℝ := ((1+‖z‖)^4)⁻¹

def mass : ℝ := ∫ z, decay z

variable {R : ℝ}

theorem one (hR : 0 < R) (y x : Source 1) : 1 ≤ bracket R y x :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR.le)

theorem scaled_norm (hR : 0 < R) (y x : Source 1) :
    1 + ‖scaled R y x‖ = bracket R y x := by
  rw [scaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_eq_div,bracket]

theorem finite_decay : Integrable decay := by
  have hdim : Module.finrank ℝ (Source 1) < 4 := by rw [BargmannInput.dim]; norm_num
  obtain ⟨_,_,h⟩ := PatchWeight.mass (volume : Measure (Source 1)) hdim
  convert (h zero_lt_one 0).1 using 1
  funext z
  simp [weight,decay]

theorem mass_nonneg : 0 ≤ mass := integral_nonneg fun z => by unfold decay; positivity

/-- The normalization of the center measure cancels the planar Jacobian. -/
theorem normalize (hR : 0 < R) (φ : Source 1 → ℝ) (x : Source 1) :
    (∫ y, φ (scaled R y x) ∂gamma R) = ∫ t, φ t := by
  unfold gamma scaled
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_sub_left_eq_self (μ := volume) (fun z => φ (R⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume φ hR.le,
    BargmannInput.dim, mul_one, inv_smul_smul₀ (by positivity : R^2 ≠ 0)]

/-- A uniform way of integrating spatial factors multiplied by translates.
No continuity or boundedness of the spatial factor is needed. -/
theorem product (hR : 0 < R) {φ g : Source 1 → ℝ}
    (hφ : Integrable φ) (hg : Integrable g) :
    Integrable (fun p => φ (scaled R p.1 p.2) * g p.2) (plane R) ∧
    (∫ p, φ (scaled R p.1 p.2) * g p.2 ∂plane R) = (∫ t, φ t) * ∫ x, g x := by
  let k (p : Source 1 × Source 1) := φ (scaled R p.1 p.2) * g p.2
  have hs : Integrable (fun z => φ (R⁻¹ • z)) :=
    hφ.comp_smul (inv_ne_zero hR.ne')
  have hj : Integrable k (volume.prod volume) := by
    have hi := hs.mul_prod hg
    have he := (MeasurePreserving.prod (Measure.measurePreserving_neg (volume : Measure (Source 1)))
        (MeasurePreserving.id (volume : Measure (Source 1)))).comp
          (measurePreserving_sub_prod volume volume)
    simpa only [Function.comp_def,Prod.map,neg_sub,id_eq,k,scaled]
      using (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  have h : Integrable k (plane R) := by
    have e : plane R = ENNReal.ofReal ((R^2)⁻¹) • ((volume : Measure (Source 1)).prod
        (volume : Measure (Source 1))) := by
      ext s hs
      rw [plane,gamma,Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs,
        lintegral_smul_measure]
    rw [e]
    exact hj.smul_measure ENNReal.ofReal_ne_top
  refine ⟨h, ?_⟩
  rw [plane, integral_prod_symm k h]
  simp only [k,integral_mul_const,normalize hR,integral_const_mul]

theorem weighted (hR : 0 < R) {g : Source 1 → ℝ} (hg : Integrable g) :
    Integrable (fun p => (bracket R p.1 p.2 ^ 4)⁻¹ * g p.2) (plane R) ∧
    (∫ p, (bracket R p.1 p.2 ^ 4)⁻¹ * g p.2 ∂plane R) = mass * ∫ x, g x := by
  simpa only [decay, scaled_norm hR, mass] using product hR finite_decay hg

end
end SedenionicHopf.OuterWindow
