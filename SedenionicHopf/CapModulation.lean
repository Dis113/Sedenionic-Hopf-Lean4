import SedenionicHopf.BargmannLinearization
import SedenionicHopf.RestrictPhysical

/-!
# Displacement of the localized Bargmann correlation

The Fourier transform of the displaced correlation differs from that
of the trace by a real exponential linear in frequency. Completing the
square in the convolution with the translated Gaussian absorbs this
linear term into a shift of the output frequency. Its remaining phase
has modulus one.
-/

namespace SedenionicHopf.CapModulation

open MeasureTheory EuclideanWirtinger GaussianWindowNorms BargmannInput BargmannLinearization
  GaussianCorrelationConsequences FourierPositive RestrictGaussian
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform Convolution

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {T ε S R : ℝ} {G : Source n → Source d}

/-- Spatial and spectral regularity for Parseval at a fixed displacement. -/
theorem regular (hT : 0 ≤ T) (_hS : 1 ≤ S) (hg : Good T ε G) (hε : ε ≤ 1) (h : Source n) :
    let l := 1 + (S^2)⁻¹
    let cs := ComplexStructure.canonical n
    let K := correlation cs l (field T G) h
    Continuous K ∧ Integrable K ∧ Integrable (𝓕 K) := by
  intro l cs K
  have hl : 0 < l := by unfold l; positivity
  letI : SigmaFinite (BargmannLift.ballMeasure (V := Source n) T) := by
    unfold BargmannLift.ballMeasure
    infer_instance
  have hi := BargmannInput.integrable hg hε
  have hw := BargmannLift.integrable_weightedInput (G := fun w j => G w j) hi
  have hb := BargmannLift.ae_norm_le_ball (V := Source n) T
  exact ⟨continuous_correlation cs l (BargmannLift.continuous_lift cs hi) h,
    BargmannCorrelation.integrable_correlation cs hl hw hb h,
    BargmannCorrelation.integrable_fourier_correlation cs hl hw hT hb h⟩

private theorem shift (hg : Good T ε G) (hε : ε ≤ 1) (h ξ : Source n) :
    let l := 1 + (S^2)⁻¹
    let cs := ComplexStructure.canonical n
    let K := correlation cs l (field T G) h
    let b := fun x => (traceDensity T S G x : ℂ)
    𝓕 K ξ = (Real.exp (π * ⟪ξ, cs.J h⟫ - π*l*‖h‖^2/2) : ℂ) * 𝓕 b ξ := by
  intro l cs K b
  have hl : 0 < l := by unfold l; positivity
  letI : SigmaFinite (BargmannLift.ballMeasure (V := Source n) T) := by
    unfold BargmannLift.ballMeasure
    infer_instance
  have hi := BargmannInput.integrable hg hε
  have hw := BargmannLift.integrable_weightedInput (G := fun w j => G w j) hi
  have hb := BargmannLift.ae_norm_le_ball (V := Source n) T
  have ha := BargmannCorrelation.fourier_correlation_shift cs hl hw hb h ξ
  rw [funext (correlation_zero cs l _)] at ha
  exact ha

private theorem exponent (hR : 0 < R) (u ξ η : Source n) (t : ℝ) :
    (π * ⟪η,u⟫ - t) + -π * R^2 * ‖ξ - (1 / (2 * R^2)) • u - η‖^2 =
    (π * ⟪ξ,u⟫ - t - π * ‖u‖^2 / (4 * R^2)) + -π * R^2 * ‖ξ - η‖^2 := by
  rw [sub_right_comm ξ, norm_sub_sq_real (ξ - η), real_inner_smul_right, inner_sub_left,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * R^2))]
  field_simp
  ring

private theorem phase_shift (y ξ η z : Source n) :
    phase (-y) (ξ-z-η) = phase (-y) (ξ-η) * conj (phase (-y) z) := by
  rw [sub_right_comm ξ, phase_symm, phase_sub, phase_symm (ξ-η), phase_symm z]

private theorem modulation {K b : Source n → ℂ} {t : ℝ} {u : Source n}
    (hR : 0 < R) (hi : Integrable K) (hb : Integrable b)
    (hf : ∀ η, 𝓕 K η = (Real.exp (π * ⟪η,u⟫ - t) : ℂ) * 𝓕 b η) (y ξ : Source n) :
    𝓕 (localize R K y) (ξ - (1 / (2 * R^2)) • u) =
      conj (phase (-y) ((1 / (2 * R^2)) • u)) *
        (Real.exp (π * ⟪ξ,u⟫ - t - π * ‖u‖^2 / (4 * R^2)) : ℂ) * 𝓕 (localize R b y) ξ := by
  rw [RestrictPhysical.spectrum hR hi, RestrictPhysical.spectrum hR hb,
    convolution_mul, convolution_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [hf, phase_shift, GaussianWindowFourier.fourier hR, GaussianWindowFourier.fourier hR]
  have he := congrArg Complex.ofReal (congrArg Real.exp (exponent hR u ξ η t))
  simp only [Real.exp_add, Complex.ofReal_mul] at he
  simp only [Complex.ofReal_mul]
  linear_combination (𝓕 b η * phase (-y) (ξ-η) * conj (phase (-y) ((1 / (2 * R^2)) • u)) *
    (↑((R^2)^n) : ℂ)) * he

private theorem combine (cs : ComplexStructure (Source n)) {l : ℝ} (hl : 0 < l)
    (hR : 0 < R) (h ξ : Source n) :
    π * ‖ξ‖^2/l + -π*l*‖h + (1/l) • cs.J ξ‖^2 =
    π * ‖h‖^2/(2 * R^2) + 2 * (π * ⟪ξ, cs.J h⟫ - π*l*‖h‖^2/2 - π * ‖cs.J h‖^2/(4 * R^2)) := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (cs.J ξ) h, cs.inner_J_left,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / l), cs.norm_J, cs.norm_J]
  field_simp
  ring

/-- The translated Gaussian converts the exponential tilt into a real
frequency shift. The correction factor is independent of the window
center and the frequency. -/
theorem identity (hT : 0 ≤ T) (hS : 1 ≤ S) (hR : 0 < R) (hg : Good T ε G) (hε : ε ≤ 1)
    (h y ξ : Source n) :
    let l := 1 + (S^2)⁻¹
    let cs := ComplexStructure.canonical n
    let K := correlation cs l (field T G) h
    let b := fun x => (traceDensity T S G x : ℂ)
    ‖𝓕 (localize R b y) ξ‖^2 * Real.exp (π * ‖ξ‖^2 / l) *
      Real.exp (-π*l*‖h + (1/l) • cs.J ξ‖^2) =
    Real.exp (π*‖h‖^2/(2*R^2)) *
      ‖𝓕 (localize R K y) (ξ - (1/(2*R^2)) • cs.J h)‖^2 := by
  intro l cs K b
  have hl : 0 < l := by unfold l; positivity
  have hi : Integrable K := (regular hT hS hg hε h).2.1
  have hb : Integrable b :=
    (Chapter20GaussianCorrelation.integrable_density cs hl (G := fun w j => G w j)
      (BargmannInput.integrable hg hε)).ofReal
  have he := modulation (t := π*l*‖h‖^2/2) (u := cs.J h) hR hi hb (shift hg hε h) y ξ
  rw [he, norm_mul, norm_mul, Complex.norm_conj, norm_phase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_assoc, ← Real.exp_add,
    combine cs hl hR h ξ, Real.exp_add, two_mul (π * ⟪ξ,cs.J h⟫ - _ - _), Real.exp_add]
  ring

/-- Parseval after frequency translation, including integrability of the
weighted spectral energy for every fixed displacement. -/
theorem integral (hT : 0 ≤ T) (hS : 1 ≤ S) (hR : 0 < R) (hg : Good T ε G) (hε : ε ≤ 1)
    (h y : Source n) :
    let l := 1 + (S^2)⁻¹
    let cs := ComplexStructure.canonical n
    let K := correlation cs l (field T G) h
    let b := fun x => (traceDensity T S G x : ℂ)
    let f := fun ξ => ‖𝓕 (localize R b y) ξ‖^2 * Real.exp (π * ‖ξ‖^2 / l) *
      Real.exp (-π*l*‖h + (1/l) • cs.J ξ‖^2)
    Integrable f ∧ (∫ ξ, f ξ) = Real.exp (π*‖h‖^2/(2*R^2)) *
      ∫ x, ‖localize R K y x‖^2 := by
  intro l cs K b f
  let z := (1 / (2 * R^2)) • cs.J h
  let g := fun ξ => ‖𝓕 (localize R K y) ξ‖^2
  have he : f = fun ξ => Real.exp (π*‖h‖^2/(2*R^2)) * g (ξ-z) :=
    funext (identity hT hS hR hg hε h y)
  obtain ⟨hc,hi,hh⟩ := regular hT hS hg hε h
  have hc' : Continuous (localize R K y) := by
    unfold localize W
    exact Continuous.mul (by fun_prop) hc
  have hi' : Integrable (localize R K y) := RestrictPhysical.integrable R hi y
  have hh' := RestrictPhysical.fourier_integrable hR hi hh y
  have hi₂ : Integrable g := ParsevalL1.integrable_fourier_norm_sq hi' hh'
  rw [he]
  refine ⟨(hi₂.comp_sub_right z).const_mul _,?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self g z, ParsevalL1.integral_norm_sq_eq hc' hi' hh']

end
end SedenionicHopf.CapModulation
