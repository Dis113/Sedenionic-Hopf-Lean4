import SedenionicHopf.ShellMatrixScalar
import SedenionicHopf.ShellMatrixFubini

/-!
# The tested matrix inequality in Lemma 20.10

The matrix trace estimate for arbitrary complex Fourier-positive tests
passes through the midpoint change of variables and the literal
Bargmann correlation formula. This retains the scalar term on the
right side of the manuscript's tested inequality.
-/

namespace SedenionicHopf.ShellMatrixTest

open MeasureTheory GaussianCorrelationConsequences FourierPositive
open scoped Real FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ} {lam : ℝ} {F : V → Fin d → ℂ}

theorem midpoint (hF : Continuous F) (hb : Integrable (density lam F))
    (φ : SchwartzMap V ℂ) :
    (∫ p : V × V, (φ (p.1 - p.2)).re * traceOverlap lam F p.1 p.2 ∂(volume.prod volume)) =
      ∫ h, (φ h).re *
        ∫ x, traceOverlap lam F (x + (1/2 : ℝ) • h) (x - (1/2 : ℝ) • h) := by
  let q (x y : V) := (φ (x-y)).re * traceOverlap lam F x y
  have hc : Continuous (fun p : V × V => (φ (p.1 - p.2)).re) :=
    Complex.continuous_re.comp (φ.continuous.comp (continuous_fst.sub continuous_snd))
  have hq : Integrable (fun p : V × V => q p.1 p.2) (volume.prod volume) :=
    (integrable_traceOverlap lam hF hb).bdd_mul hc.aestronglyMeasurable
      ⟨SchwartzMap.seminorm ℂ 0 0 φ, fun p => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          (φ.norm_le_seminorm ℂ _)⟩
  refine (integral_midpoint_eq (q := q) hq).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with h
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold q
  rw [show x + (1/2 : ℝ) • h - (x - (1/2 : ℝ) • h) = h by module]

/-- The tested inequality before Gaussian correction and normalization by V. -/
theorem test [NeZero d] (cs : ComplexStructure V) {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) {G : V → Fin d → ℂ}
    (hi : ∀ j, Integrable (fun w => G w j) (BargmannLift.ballMeasure T))
    {φ : SchwartzMap V ℂ} (hφ : HasNonnegativeFourier φ) :
    let F := BargmannLift.lift cs T G
    let D := deconvolved lam F
    let b := density lam F
    (d : ℝ)⁻¹ * (∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (b x : ℂ)) ξ‖ ^ 2) ≤
      ∫ ξ, (∫ h, φ h *
        (Real.exp (-π * lam * ‖h + (1 / lam) • cs.J ξ‖ ^ 2) : ℂ)).re * ‖D ξ‖ ^ 2 := by
  intro F D b
  have hF : Continuous F := BargmannLift.continuous_lift cs hi
  have hb : Integrable b := Chapter20GaussianCorrelation.integrable_density cs hlam hi
  have hD : Integrable (fun ξ => ‖D ξ‖ ^ 2) :=
    Chapter20GaussianCorrelation.integrable_norm_sq_deconvolved cs hlam hi hT.le
  refine (ShellMatrixScalar.scalar hF hb hφ).trans_eq ?_
  rw [midpoint hF hb, ← ShellMatrixFubini.interchange cs hlam hD φ]
  apply integral_congr_ae
  filter_upwards with h
  exact congrArg ((φ h).re * ·)
    (Chapter20GaussianCorrelation.correlation_integral_eq cs hlam hi hT.le h)

end
end SedenionicHopf.ShellMatrixTest
