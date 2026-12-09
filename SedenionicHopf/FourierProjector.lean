import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# The scalar part retained by a positive integral kernel

For a field of Hermitian trace-one matrices, subtracting `I / d` leaves a
traceless field. This file proves the exact decomposition of the integral
of `K(x,y) * Re (trace (P(x) P(y)))` into its scalar contribution and the
sum of the kernel quadratic forms on the actual centered matrix entries.

Nonnegativity of those scalar quadratic forms therefore gives the lower
bound used in the Fourier transfer argument. The Fourier positivity
theorem and the holomorphic estimates leading to Theorem 20.5 are separate
results; no projective energy-density bound is assumed or asserted here.
-/

namespace SedenionicHopf.FourierProjector

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Subtract the actual scalar matrix `I / d`. -/
def centered {d : ℕ} (A : CMat d) : CMat d :=
  A - (d : ℂ)⁻¹ • 1

variable {d : ℕ}

/-- Centering a trace-one matrix gives trace zero. -/
theorem trace_centered [NeZero d] (A : CMat d) (hA : Matrix.trace A = 1) :
    Matrix.trace (centered A) = 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [centered, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hA, hd]

/-- Centering preserves Hermitian symmetry. -/
theorem isHermitian_centered (A : CMat d) (hA : A.IsHermitian) :
    (centered A).IsHermitian := by
  unfold centered Matrix.IsHermitian
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq]

/-- The scalar and centered contributions to the product trace. -/
theorem trace_centered_mul_centered [NeZero d] (A B : CMat d)
    (hA : Matrix.trace A = 1) (hB : Matrix.trace B = 1) :
    Matrix.trace (centered A * centered B) =
      Matrix.trace (A * B) - (d : ℂ)⁻¹ := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [centered, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hA, hB]
  field_simp

/-- The real product trace of Hermitian matrices is the sum of the scalar
products of their entries, with the orientation used by the Fourier kernel. -/
theorem re_trace_mul_eq_entry_sum (A B : CMat d) (hA : A.IsHermitian) :
    (Matrix.trace (A * B)).re =
      ∑ i, ∑ j, (B i j * conj (A i j)).re := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hA.apply j i]
  rfl

/-- Exact scalar/traceless decomposition for two trace-one Hermitian matrices. -/
theorem re_trace_mul_split [NeZero d] (A B : CMat d) (hA : A.IsHermitian)
    (htA : Matrix.trace A = 1) (htB : Matrix.trace B = 1) :
    (Matrix.trace (A * B)).re = (d : ℝ)⁻¹ +
      ∑ i, ∑ j, (centered B i j * conj (centered A i j)).re := by
  have h := trace_centered_mul_centered A B htA htB
  have h' := congrArg Complex.re h
  rw [re_trace_mul_eq_entry_sum _ _ (isHermitian_centered A hA)] at h'
  simp only [Complex.sub_re, Complex.inv_re, Complex.natCast_re,
    Complex.normSq_natCast] at h'
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hinv : (d : ℝ) / ((d : ℝ) * (d : ℝ)) = (d : ℝ)⁻¹ := by
    field_simp
  rw [hinv] at h'
  linarith

section Integral

variable [NeZero d] {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The actual weighted product trace. -/
def traceIntegrand (K : X → X → ℝ) (P : X → CMat d) (xy : X × X) : ℝ :=
  K xy.1 xy.2 * (Matrix.trace (P xy.1 * P xy.2)).re

/-- One scalar kernel quadratic form on an actual centered matrix entry. -/
def entryIntegrand (K : X → X → ℝ) (P : X → CMat d)
    (i j : Fin d) (xy : X × X) : ℝ :=
  K xy.1 xy.2 * (centered (P xy.2) i j * conj (centered (P xy.1) i j)).re

theorem traceIntegrand_split_ae (K : X → X → ℝ) (P : X → CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1) :
    traceIntegrand K P =ᵐ[μ.prod μ]
      fun xy => (d : ℝ)⁻¹ * K xy.1 xy.2 + ∑ i, ∑ j, entryIntegrand K P i j xy := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hHerm,
    Measure.quasiMeasurePreserving_fst.ae hTrace,
    Measure.quasiMeasurePreserving_snd.ae hTrace] with xy hH hT₁ hT₂
  dsimp [traceIntegrand, entryIntegrand]
  rw [re_trace_mul_split _ _ hH hT₁ hT₂]
  simp only [mul_add, Finset.mul_sum]
  rw [mul_comm (K xy.1 xy.2)]
  rfl

/-- The full continuum integral decomposition. Integrability of the scalar
kernel and each centered-entry form is explicit. -/
theorem integral_trace_split (K : X → X → ℝ) (P : X → CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hK : Integrable (fun xy : X × X => K xy.1 xy.2) (μ.prod μ))
    (hEntry : ∀ i j, Integrable (entryIntegrand K P i j) (μ.prod μ)) :
    (∫ xy, traceIntegrand K P xy ∂μ.prod μ) =
      (d : ℝ)⁻¹ * (∫ xy : X × X, K xy.1 xy.2 ∂μ.prod μ) +
        ∑ i, ∑ j, ∫ xy, entryIntegrand K P i j xy ∂μ.prod μ := by
  rw [integral_congr_ae (traceIntegrand_split_ae μ K P hHerm hTrace)]
  have hSum : Integrable (fun xy => ∑ i, ∑ j, entryIntegrand K P i j xy) (μ.prod μ) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hEntry i j))
  rw [integral_add (hK.const_mul _) hSum, integral_const_mul,
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hEntry i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finset_sum _ (fun j _ => hEntry i j)

/-- The same explicit hypotheses guarantee that the actual trace integrand
is integrable, so its Bochner integral is not using the nonintegrable default. -/
theorem traceIntegrand_integrable (K : X → X → ℝ) (P : X → CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hK : Integrable (fun xy : X × X => K xy.1 xy.2) (μ.prod μ))
    (hEntry : ∀ i j, Integrable (entryIntegrand K P i j) (μ.prod μ)) :
    Integrable (traceIntegrand K P) (μ.prod μ) := by
  have hSum : Integrable (fun xy => ∑ i, ∑ j, entryIntegrand K P i j xy) (μ.prod μ) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hEntry i j))
  exact ((hK.const_mul _).add hSum).congr
    (traceIntegrand_split_ae μ K P hHerm hTrace).symm

/-- A kernel positive on the centered entries retains the scalar contribution
`I / d`. The lower bound is proved from the exact integral decomposition. -/
theorem scalar_le_integral_trace (K : X → X → ℝ) (P : X → CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hK : Integrable (fun xy : X × X => K xy.1 xy.2) (μ.prod μ))
    (hEntry : ∀ i j, Integrable (entryIntegrand K P i j) (μ.prod μ))
    (hPositive : ∀ i j, 0 ≤ ∫ xy, entryIntegrand K P i j xy ∂μ.prod μ) :
    (d : ℝ)⁻¹ * (∫ xy : X × X, K xy.1 xy.2 ∂μ.prod μ) ≤
      ∫ xy, traceIntegrand K P xy ∂μ.prod μ := by
  rw [integral_trace_split μ K P hHerm hTrace hK hEntry]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hPositive i j)

omit [NeZero d] in
/-- Integrability of a bounded kernel times the quadratic form of an `L¹`
entry. No square-integrability assumption is needed on the entry. -/
theorem entryIntegrand_integrable_of_bounded_kernel
    (K : X → X → ℝ) (P : X → CMat d) (i j : Fin d)
    (hP : Integrable (fun x => centered (P x) i j) μ)
    (hK : AEStronglyMeasurable (fun xy : X × X => K xy.1 xy.2) (μ.prod μ))
    {C : ℝ} (hBound : ∀ᵐ xy ∂μ.prod μ, ‖K xy.1 xy.2‖ ≤ C) :
    Integrable (entryIntegrand K P i j) (μ.prod μ) := by
  have hPair : Integrable
      (fun xy : X × X =>
        (centered (P xy.2) i j * conj (centered (P xy.1) i j)).re) (μ.prod μ) := by
    apply hP.op_fst_snd (op := fun x y : ℂ => (y * conj x).re)
      (Complex.continuous_re.comp (continuous_snd.mul (continuous_star.comp continuous_fst))) _ hP
    refine ⟨1, ?_⟩
    intro x y
    simpa [mul_comm] using Complex.abs_re_le_norm (y * conj x)
  exact hPair.bdd_mul' hK hBound

omit [NeZero d] in
/-- An integrable entry remains integrable after subtracting the constant
entry of `I / d` on a finite measure space. -/
theorem integrable_centered_entry [IsFiniteMeasure μ]
    (P : X → CMat d) (i j : Fin d)
    (hP : Integrable (fun x => P x i j) μ) :
    Integrable (fun x => centered (P x) i j) μ := by
  exact hP.sub (integrable_const (((d : ℂ)⁻¹ • (1 : CMat d)) i j))

/-- A directly usable finite-measure form of the scalar lower bound.
Only the matrix entries themselves must be integrable; boundedness of the
measurable kernel supplies all product-integrability requirements. -/
theorem scalar_le_integral_trace_of_bounded_kernel [IsFiniteMeasure μ]
    (K : X → X → ℝ) (P : X → CMat d)
    (hHerm : ∀ᵐ x ∂μ, (P x).IsHermitian)
    (hTrace : ∀ᵐ x ∂μ, Matrix.trace (P x) = 1)
    (hP : ∀ i j, Integrable (fun x => P x i j) μ)
    (hK : AEStronglyMeasurable (fun xy : X × X => K xy.1 xy.2) (μ.prod μ))
    {C : ℝ} (hBound : ∀ᵐ xy ∂μ.prod μ, ‖K xy.1 xy.2‖ ≤ C)
    (hPositive : ∀ i j, 0 ≤ ∫ xy, entryIntegrand K P i j xy ∂μ.prod μ) :
    (d : ℝ)⁻¹ * (∫ xy : X × X, K xy.1 xy.2 ∂μ.prod μ) ≤
      ∫ xy, traceIntegrand K P xy ∂μ.prod μ := by
  apply scalar_le_integral_trace μ K P hHerm hTrace
  · exact (integrable_const C).mono' hK hBound
  · intro i j
    exact entryIntegrand_integrable_of_bounded_kernel μ K P i j
      (integrable_centered_entry μ P i j (hP i j)) hK hBound
  · exact hPositive

end Integral

end
end SedenionicHopf.FourierProjector
