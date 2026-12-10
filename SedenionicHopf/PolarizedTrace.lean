import SedenionicHopf.PolarizedKernel
import Mathlib.MeasureTheory.Group.FundamentalDomain
import SedenionicHopf.PolarizedSpan

/-!
# Integrating the diagonal in Proposition 20.6

A nonzero frequency has a translation that reverses its cosine. The
integral over a fundamental domain is unchanged by this translation.
Absolute Gaussian summability allows the resulting cancellation to be
applied to the full diagonal.
-/

namespace SedenionicHopf.PolarizedTrace

open MeasureTheory Real PolarizedMultiplier PolarizedKernel
open scoped Pointwise InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def wave (q : ℕ) (w z : E) : ℝ := Real.cos (2*π*q*(⟪w, z⟫_ℂ).im)

private theorem wave_period {q : ℕ} {w a : E} {k : ℤ}
    (hk : (⟪w, a⟫_ℂ).im = k) (z : E) : wave q w (a+z) = wave q w z := by
  unfold wave
  rw [inner_add_right, Complex.add_im, hk]
  convert Real.cos_add_int_mul_two_pi (2*π*q*(⟪w, z⟫_ℂ).im) ((q : ℤ) * k) using 2
  push_cast
  ring

private theorem wave_sign {q : ℕ} (hq : 0 < q) {w : E} (hw : w ≠ 0) :
    ∃ a : E, ∀ z, wave q w (a+z) = -wave q w z := by
  let x : ℝ := 1 / (2 * q * ‖w‖^2)
  let a := ((x : ℂ) * Complex.I) • w
  have he : (⟪w, a⟫_ℂ).im = x * ‖w‖^2 := by
    have hw' : ⟪w, w⟫_ℂ = (‖w‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
    rw [show a = ((x : ℂ) * Complex.I) • w by rfl, inner_smul_right, hw',
      ← Complex.ofReal_pow]
    simp [Complex.mul_im, Complex.mul_re, pow_two]
  refine ⟨a, fun z => ?_⟩
  unfold wave
  rw [inner_add_right, Complex.add_im, he, ← Real.cos_add_pi]
  congr 1
  unfold x
  have hw0 := norm_pos_iff.mpr hw
  field_simp
  ring

variable
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {Γ : Submodule ℤ E} [Countable Γ] {F : Set E}

private theorem wave_integral {q : ℕ} (hq : 0 < q) {w : E} (hw : w ≠ 0)
    (hF : IsAddFundamentalDomain Γ F ν)
    (hp : ∀ g : Γ, ∃ k : ℤ, (⟪w, (g : E)⟫_ℂ).im = k) :
    ∫ z in F, wave q w z ∂ν = 0 := by
  letI : MeasurableVAdd Γ E := inferInstanceAs (MeasurableVAdd Γ.toAddSubgroup E)
  letI : VAddInvariantMeasure Γ E ν := inferInstanceAs (VAddInvariantMeasure Γ.toAddSubgroup E ν)
  letI : VAddCommClass E Γ E := ⟨fun a g x => add_left_comm a (g : E) x⟩
  obtain ⟨a, ha⟩ := wave_sign hq hw
  have h : (∫ z in F, wave q w z ∂ν) = ∫ z in a +ᵥ F, wave q w z ∂ν := by
    apply hF.setIntegral_eq (hF.vadd_of_comm a)
    intro g z
    exact wave_period (hp g).choose_spec z
  change _ = ∫ z in (fun x : E => a+x) '' F, wave q w z ∂ν at h
  rw [(measurePreserving_add_left ν a).setIntegral_image_emb (measurableEmbedding_addLeft a)] at h
  simp_rw [ha, integral_neg] at h
  linarith

open PolarizedSpan

variable [Nonempty ι]

/-- The nonconstant frequencies contribute exactly zero on the half-open
cell of the lattice. No orthonormal basis or reproduction hypothesis enters. -/
theorem integral_normalizedDiagonal (n : ℕ) {q : ℕ} (hq : 0 < q) (b : Basis ι ℝ E)
    {B : ι → ι → ℤ} (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    (∫ z in ZSpan.fundamentalDomain b, normalizedDiagonal n q b B z ∂ν) =
      ν.real (ZSpan.fundamentalDomain b) := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  letI := countable_span b
  let F := ZSpan.fundamentalDomain b
  obtain ⟨hF, _, _, hfin⟩ := fundamental_domain b ν
  obtain ⟨s, _, hμ, hmin⟩ := exists_minimum b
  let g := fun r => Real.exp (-(π*(q : ℝ)/2) * ‖point b r‖^2)
  let f := fun r z => (chi q B r).re * g r * wave q (point b r) z
  have hsum : Summable g := by
    simpa only [pow_zero, one_mul] using PolarizedGaussian.summable_weight
      (Real.sqrt_pos.mpr hμ) (point_separated hmin) (by positivity : 0 < π*(q : ℝ)/2) 0
  have hbound (r z) : ‖f r z‖ ≤ g r := by
    rw [show f r z = (diagonalTerm q b B z r).re by exact (re_diagonalTerm q b B z r).symm,
      Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_diagonalTerm q b B z r)
  have hgc (r) : Integrable (fun _ : E => g r) (ν.restrict F) :=
    integrableOn_const.mpr (Or.inr hfin.lt_top)
  have hi (r) : Integrable (f r) (ν.restrict F) := by
    have hc : Continuous (f r) := by unfold f wave; fun_prop
    exact (hgc r).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hbound r))
  have hI : Summable (fun r => ∫ z in F, ‖f r z‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun r => integral_nonneg (fun z => norm_nonneg _))
      (fun r => ?_) (hsum.mul_left (ν.real F))
    simpa only [setIntegral_const, smul_eq_mul] using integral_mono (hi r).norm (hgc r) (hbound r)
  simp_rw [normalizedDiagonal_eq n hq B hμ hmin]
  change (∫ z in F, ∑' r, f r z ∂ν) = ν.real F
  rw [← integral_tsum_of_summable_integral_norm hi hI]
  rw [tsum_eq_single (0 : ι → ℤ)]
  · have hz : f 0 = fun _ => 1 := by
      funext z
      simp [f, g, wave, point, chi, upper]
    rw [hz, setIntegral_const, smul_eq_mul, mul_one]
  · intro r hr
    have hw : point b r ≠ 0 := mt (point_eq_zero b r).mp hr
    have hp : ∀ a : Submodule.span ℤ (Set.range b), ∃ k : ℤ,
        (⟪point b r, (a : E)⟫_ℂ).im = k := by
      intro a
      obtain ⟨t, ht⟩ := point_surjective b a
      exact ⟨pairing B t r, by rw [← ht, pairing_im hB]⟩
    unfold f
    rw [integral_const_mul, wave_integral hq hw hF hp, mul_zero]

/-- Trace of the analytic kernel in the manuscript's Gaussian weight. -/
theorem integral_weighted_kernel (n : ℕ) {q : ℕ} (hq : 0 < q) (b : Basis ι ℝ E)
    {B : ι → ι → ℤ} (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (ν : Measure E)
    [ν.IsAddHaarMeasure] :
    (∫ z in ZSpan.fundamentalDomain b,
      Real.exp (-π * (q : ℝ) * ‖z‖^2) * (kernel n q b B z z).re ∂ν) =
      (q : ℝ)^n * ν.real (ZSpan.fundamentalDomain b) := by
  simp_rw [weighted_diagonal_re n hq b B]
  rw [integral_const_mul, integral_normalizedDiagonal n hq b hB ν]

/-- A finite family of sections with unit weighted norms whose squared
norms sum to the kernel diagonal has exactly q^n members at covolume one. -/
theorem card_of_diagonal {J : Type*} [Fintype J] (n : ℕ) {q : ℕ} (hq : 0 < q)
    (b : Basis ι ℝ E) {B : ι → ι → ℤ} (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (ν : Measure E) [ν.IsAddHaarMeasure] (hvol : ν.real (ZSpan.fundamentalDomain b) = 1)
    (f : J → E → ℂ)
    (hn : ∀ j, (∫ z in ZSpan.fundamentalDomain b,
      ‖f j z‖^2 * Real.exp (-π * (q : ℝ) * ‖z‖^2) ∂ν) = 1)
    (hdiag : ∀ z, ∑ j, ‖f j z‖^2 = (kernel n q b B z z).re) :
    Fintype.card J = q^n := by
  let F := ZSpan.fundamentalDomain b
  let g := fun j z => ‖f j z‖^2 * Real.exp (-π * (q : ℝ) * ‖z‖^2)
  have hi (j : J) : Integrable (g j) (ν.restrict F) := by
    by_contra h
    have h1 : (∫ z in F, g j z ∂ν) = 1 := hn j
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have h : (Fintype.card J : ℝ) = (q : ℝ)^n := by
    calc
      _ = ∑ j, ∫ z in F, g j z ∂ν := by
        change _ = ∑ j, ∫ z in ZSpan.fundamentalDomain b, g j z ∂ν
        simp only [g, hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = ∫ z in F, ∑ j, g j z ∂ν := (integral_finset_sum _ (fun j _ => hi j)).symm
      _ = ∫ z in F, Real.exp (-π * (q : ℝ) * ‖z‖^2) * (kernel n q b B z z).re ∂ν := by
        simp_rw [g, ← Finset.sum_mul, hdiag, mul_comm _ (Real.exp _)]
      _ = _ := by simpa only [hvol, mul_one] using integral_weighted_kernel n hq b hB ν
  exact_mod_cast h

end

end SedenionicHopf.PolarizedTrace
