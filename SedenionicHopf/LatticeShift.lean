import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.FourierPositive
import SedenionicHopf.PolarizedSpan

/-!
# A shift inequality for finite Fourier-positive configurations

The sum of the kernel over pairwise differences is maximal at zero
shift. The argument works on each finite set separately without a
choice of lattice basis.
-/

namespace SedenionicHopf.LatticeShift

open MeasureTheory EuclideanWirtinger FourierPositive
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} {n : ℕ} {a : SchwartzMap (Source n) ℂ}

private def spectrum (a : SchwartzMap (Source n) ℂ) (x : ι → Source n)
    (F : Finset ι) (u ξ : Source n) : ℂ :=
  ∑ i ∈ F, ∑ j ∈ F, phase (x i - x j + u) ξ * 𝓕 a ξ

private theorem representation (a : SchwartzMap (Source n) ℂ) (x : ι → Source n)
    (F : Finset ι) (u : Source n) :
    Integrable (fun ξ => (spectrum a x F u ξ).re) ∧
    (∑ i ∈ F, ∑ j ∈ F, (a (x i - x j + u)).re) =
      ∫ ξ, (spectrum a x F u ξ).re := by
  have h (i j : ι) := integrable_phase_mul (x i - x j + u) (fourier_integrable a)
  have hi : Integrable (spectrum a x F u) := integrable_finset_sum F fun i _ =>
    integrable_finset_sum F fun j _ => h i j
  refine ⟨hi.re,(Eq.trans ?_ (integral_re hi).symm)⟩
  change _ = (∫ ξ, spectrum a x F u ξ).re
  unfold spectrum
  rw [integral_finset_sum F (fun i _ => integrable_finset_sum F (fun j _ => h i j)),
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum F (fun j _ => h i j), Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (inversion _ _)

private theorem shifted (ha : HasNonnegativeFourier a) (x : ι → Source n)
    (F : Finset ι) (u ξ : Source n) :
    (spectrum a x F u ξ).re = ‖∑ i ∈ F, phase (x i) ξ‖ ^ 2 *
      (phase u ξ).re * (𝓕 a ξ).re := by
  have h (y : Source n) : phase (y + u) ξ = phase y ξ * phase u ξ := by
    simp only [phase, inner_add_left, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
  have hh : spectrum a x F u ξ =
      ((‖∑ i ∈ F, phase (x i) ξ‖ ^ 2 : ℝ) : ℂ) * phase u ξ * 𝓕 a ξ := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [spectrum, h, phase_sub, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hh]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (ha ξ).1,
    zero_mul, mul_zero, sub_zero]

/-- A common shift cannot increase the real part of the pair sum.
Neither injectivity of the configuration nor real-valuedness of the
Schwartz function is required. -/
theorem peak (ha : HasNonnegativeFourier a) (x : ι → Source n)
    (F : Finset ι) (u : Source n) :
    (∑ i ∈ F, ∑ j ∈ F, (a (x i - x j + u)).re) ≤
      ∑ i ∈ F, ∑ j ∈ F, (a (x i - x j)).re := by
  obtain ⟨hu,he⟩ := representation a x F u
  obtain ⟨h0,hz⟩ := representation a x F 0
  simp only [add_zero] at hz
  rw [he,hz]
  apply integral_mono hu h0
  intro ξ
  dsimp only
  rw [shifted ha, shifted ha]
  apply mul_le_mul_of_nonneg_right _ (ha ξ).2
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Complex.re_le_norm _).trans_eq (by simp [norm_phase, show phase (0 : Source n) ξ = 1
      by simp [phase]])

open PolarizedMultiplier PolarizedSpan
open scoped Pointwise

variable [Fintype ι]

/-- The finite shift inequality averaged over the covolume-one cell. -/
theorem integrated (ha : HasNonnegativeFourier a) (b : Basis ι ℝ (Source n))
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) (F : Finset (ι → ℤ)) :
    let D := ZSpan.fundamentalDomain b
    (∑ i ∈ F, ∑ j ∈ F, ∫ x in D, (a (point b (i - j) + x)).re) ≤
      ∑ i ∈ F, ∑ j ∈ F, (a (point b (i - j))).re := by
  intro D
  have hsub (i j : ι → ℤ) : point b (i - j) = point b i - point b j := by
    simp only [← coe_pointEquiv, map_sub, Submodule.coe_sub]
  have hi (i j : ι → ℤ) :
      IntegrableOn (fun x => (a (point b (i - j) + x)).re) D :=
    (a.integrable.comp_add_left _).re.integrableOn
  have hf := (fundamental_domain b volume).2.2.2
  let M := ∑ i ∈ F, ∑ j ∈ F, (a (point b (i - j))).re
  have hc : IntegrableOn (fun _ => M) D := integrableOn_const.mpr (.inr hf.lt_top)
  have hp (x : Source n) :
      (∑ i ∈ F, ∑ j ∈ F, (a (point b (i - j) + x)).re) ≤ M := by
    unfold M
    simp only [hsub]
    exact peak ha (point b) F x
  have h := integral_mono (integrable_finset_sum F fun i _ =>
    integrable_finset_sum F fun j _ => hi i j) hc hp
  rw [integral_finset_sum F (fun i _ => integrable_finset_sum F fun j _ => hi i j),
    setIntegral_const, hvol, one_smul] at h
  exact le_trans (Finset.sum_le_sum fun i _ =>
    (integral_finset_sum F fun j _ => hi i j).symm.le) h

/-- Lattice translates of one cell recover the Fourier integral at
zero as a convergent sum of real integrals. -/
theorem cell_sum (a : SchwartzMap (Source n) ℂ) (b : Basis ι ℝ (Source n)) :
    let D := ZSpan.fundamentalDomain b
    HasSum (fun k : ι → ℤ => ∫ x in D, (a (point b k + x)).re) (𝓕 a 0).re := by
  intro D
  let Γ := Submodule.span ℤ (Set.range b)
  letI := countable_span b
  letI : MeasurableVAdd Γ (Source n) :=
    inferInstanceAs (MeasurableVAdd Γ.toAddSubgroup (Source n))
  letI : VAddInvariantMeasure Γ (Source n) volume :=
    inferInstanceAs (VAddInvariantMeasure Γ.toAddSubgroup (Source n) volume)
  have hd : IsAddFundamentalDomain Γ D volume := (fundamental_domain b volume).1
  have hm := hd.sum_restrict_of_ac (by rfl : (volume : Measure (Source n)) ≪ volume)
  let f := fun x => (a x).re
  have hi : Integrable f (Measure.sum fun g : Γ => volume.restrict (g +ᵥ D)) := by
    rw [hm]; exact a.integrable.re
  have hs := hasSum_integral_measure hi
  rw [hm] at hs
  have h0 : (∫ x, f x) = (𝓕 a 0).re := by
    have he : 𝓕 a 0 = ∫ x, a x := by simp [Real.fourierIntegral_eq]
    rw [he]
    exact integral_re a.integrable
  rw [h0] at hs
  refine ((pointEquiv b).toEquiv.hasSum_iff.mpr hs).congr_fun ?_
  intro k
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
  rw [← coe_pointEquiv]
  symm
  exact (measurePreserving_add_left volume (pointEquiv b k : Source n)).setIntegral_image_emb
    (measurableEmbedding_addLeft _) f D

end
end SedenionicHopf.LatticeShift
