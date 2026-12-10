import SedenionicHopf.BargmannMatrixMass
import SedenionicHopf.FourierPositive

/-!
# Retaining the scalar term for a variable trace

The weighted outer product has trace b(x). Subtract b(x) I / d,
expand the complex trace of the product and apply Fourier positivity
to each centered entry. No normalization at zeros of the lift is needed.
-/

namespace SedenionicHopf.ShellMatrixScalar

open Matrix MeasureTheory GaussianCorrelationConsequences BargmannMatrixMass FourierPositive
open scoped ComplexConjugate FourierTransform ComplexOrder

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {d : ℕ} {lam : ℝ} {F : V → Fin d → ℂ}

private def centered (lam : ℝ) (F : V → Fin d → ℂ) (x : V) : Matrix (Fin d) (Fin d) ℂ :=
  matrixField lam F x - ((d : ℂ)⁻¹ * (density lam F x : ℂ)) • 1

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hermitian (lam : ℝ) (F : V → Fin d → ℂ) (x : V) :
    (centered lam F x).IsHermitian := by
  unfold centered IsHermitian
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    (posSemidef_matrixField lam F x).isHermitian.eq]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem trace_split [NeZero d] (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) :
    (traceOverlap lam F x y : ℂ) =
      (d : ℂ)⁻¹ * (density lam F y : ℂ) * conj (density lam F x : ℂ) +
      ∑ i, ∑ j, centered lam F y i j * conj (centered lam F x i j) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have he : (∑ i, ∑ j, centered lam F y i j * conj (centered lam F x i j)) =
      Matrix.trace (centered lam F x * centered lam F y) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (centered lam F y i j * ·) ((hermitian lam F x).apply j i)
  rw [he]
  simp only [centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    trace_matrixField_mul, trace_matrixField, density_eq, Complex.conj_ofReal]
  field_simp
  ring

private theorem integrable_centered (hF : Continuous F) (hb : Integrable (density lam F))
    (i j : Fin d) : Integrable (fun x => centered lam F x i j) := by
  have h := integrable_entry (fun k => (continuous_apply k).comp hF) hb i j
  exact h.sub ((hb.ofReal.const_mul (d : ℂ)⁻¹).mul_const ((1 : Matrix (Fin d) (Fin d) ℂ) i j))

private theorem scalar_eq (φ : SchwartzMap V ℂ) {b : V → ℝ} (hb : Integrable b) :
    (∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (b x : ℂ)) ξ‖ ^ 2) =
      (∫ p : V × V, φ (p.1 - p.2) * (b p.2 : ℂ) * conj (b p.1 : ℂ)
        ∂(volume.prod volume)).re := by
  have he := congrArg RCLike.re (quadratic_eq φ hb.ofReal)
  rw [← integral_re (spectral_quadratic_integrable φ hb.ofReal)] at he
  change (∫ p : V × V, φ (p.1 - p.2) * (b p.2 : ℂ) * conj (b p.1 : ℂ)
      ∂(volume.prod volume)).re =
    ∫ ξ, (𝓕 φ ξ * ((‖transform volume (fun x => (b x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ)).re at he
  simpa only [transform_volume, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using he.symm

private theorem keep_scalar {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℝ) {s : X → ℂ} {e : Fin d → Fin d → X → ℝ}
    (hs : Integrable s μ)
    (hi : ∀ i j, Integrable (e i j) μ) (hn : ∀ i j, 0 ≤ ∫ p, e i j p ∂μ) :
    c * (∫ p, s p ∂μ).re ≤ ∫ p, c * (s p).re + ∑ i, ∑ j, e i j p ∂μ := by
  have hrow (i : Fin d) : Integrable (fun p => ∑ j, e i j p) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have hs' : Integrable (fun p => (s p).re) μ := hs.re
  rw [integral_add (hs'.const_mul _) (integrable_finset_sum _ (fun i _ => hrow i)),
    integral_const_mul, integral_finset_sum _ (fun i _ => hrow i)]
  have heq : (∫ p, (s p).re ∂μ) = (∫ p, s p ∂μ).re := integral_re hs
  rw [heq]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  exact Finset.sum_nonneg fun j _ => hn i j

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem pointwise [NeZero d] (lam : ℝ) (F : V → Fin d → ℂ) (x y : V) (z : ℂ) :
    z.re * traceOverlap lam F x y =
      (d : ℝ)⁻¹ * (z * (density lam F y : ℂ) * conj (density lam F x : ℂ)).re +
        ∑ i, ∑ j, (z * centered lam F y i j * conj (centered lam F x i j)).re := by
  have hh : z * (traceOverlap lam F x y : ℂ) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) * (z * (density lam F y : ℂ) * conj (density lam F x : ℂ)) +
      ∑ i, ∑ j, z * centered lam F y i j * conj (centered lam F x i j) := by
    rw [trace_split]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, mul_add, Finset.mul_sum, mul_assoc]
    ring
  simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using congrArg Complex.re hh

private theorem nonneg {φ : SchwartzMap V ℂ} (hφ : HasNonnegativeFourier φ)
    {f : V → ℂ} (hf : Integrable f) :
    0 ≤ ∫ p : V × V, (φ (p.1-p.2) * f p.2 * conj (f p.1)).re ∂(volume.prod volume) := by
  have h := quadratic_nonneg hφ hf
  change 0 ≤ RCLike.re (∫ p : V × V, φ (p.1-p.2) * f p.2 * conj (f p.1)
    ∂(volume.prod volume)) at h
  rw [← integral_re (quadratic_integrable φ hf)] at h
  exact h

private theorem re_integrable (φ : SchwartzMap V ℂ) {f : V → ℂ} (hf : Integrable f) :
    Integrable (fun p : V × V => (φ (p.1-p.2) * f p.2 * conj (f p.1)).re)
      (volume.prod volume) := (quadratic_integrable φ hf).re

private theorem compare {φ : SchwartzMap V ℂ} (hφ : HasNonnegativeFourier φ)
    {b : V → ℝ} (hb : Integrable b)
    {f : Fin d → Fin d → V → ℂ} (hf : ∀ i j, Integrable (f i j))
    (g : V → V → ℝ)
    (he : ∀ x y : V, (φ (x - y)).re * g x y =
      (d : ℝ)⁻¹ * (φ (x-y) * (b y : ℂ) * conj (b x : ℂ)).re +
        ∑ i, ∑ j, (φ (x-y) * f i j y * conj (f i j x)).re) :
    (d : ℝ)⁻¹ * (∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (b x : ℂ)) ξ‖ ^ 2) ≤
      ∫ p : V × V, (φ (p.1 - p.2)).re * g p.1 p.2 ∂(volume.prod volume) := by
  let e (i j : Fin d) (p : V × V) := (φ (p.1-p.2) * f i j p.2 * conj (f i j p.1)).re
  let s (p : V × V) := φ (p.1 - p.2) * (b p.2 : ℂ) * conj (b p.1 : ℂ)
  have hi (i j : Fin d) : Integrable (e i j) (volume.prod volume) :=
    re_integrable φ (hf i j)
  have hn (i j : Fin d) : 0 ≤ ∫ p, e i j p ∂(volume.prod volume) :=
    nonneg hφ (hf i j)
  have hs : Integrable s (volume.prod volume) := quadratic_integrable φ hb.ofReal
  rw [scalar_eq φ hb]
  refine (keep_scalar (d : ℝ)⁻¹ (s := s) (e := e) hs hi hn).trans_eq ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => (he p.1 p.2).symm)

/-- The spectral trace contribution survives against a complex Schwartz
test whose Fourier transform is real and nonnegative. -/
theorem scalar [NeZero d] (hF : Continuous F) (hb : Integrable (density lam F))
    {φ : SchwartzMap V ℂ} (hφ : HasNonnegativeFourier φ) :
    (d : ℝ)⁻¹ * (∫ ξ, (𝓕 φ ξ).re * ‖𝓕 (fun x => (density lam F x : ℂ)) ξ‖ ^ 2) ≤
      ∫ p : V × V, (φ (p.1 - p.2)).re * traceOverlap lam F p.1 p.2
        ∂(volume.prod volume) := by
  exact compare hφ hb (f := fun i j x => centered lam F x i j) (integrable_centered hF hb)
    (traceOverlap lam F) (fun x y => pointwise lam F x y (φ (x-y)))

end
end SedenionicHopf.ShellMatrixScalar
