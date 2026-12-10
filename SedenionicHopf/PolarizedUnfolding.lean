import SedenionicHopf.PolarizedKernel
import SedenionicHopf.PolarizedSpan

/-!
# Unfolding the polarized kernel in Proposition 20.6

The automorphy law transports a translated whole-space integrand to a
single summand of the lattice kernel on the fundamental cell. Integrability
on the full source justifies the exchange of the series and integral.
-/

namespace SedenionicHopf.PolarizedUnfolding

open MeasureTheory Real PolarizedMultiplier PolarizedKernel PolarizedSpan
open scoped Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem conj_inverse (q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (r : ι → ℤ) (x : E) :
    conj (multiplier q b B (-r) (x + point b r)) *
      (Real.exp (-π*q*‖x‖^2) : ℂ) =
    multiplier q b B r x * (Real.exp (-π*q*‖x + point b r‖^2) : ℂ) := by
  have hprod := (multiplier_add q hB r (-r) x).symm
  rw [add_neg_cancel] at hprod
  have h0 : multiplier q b B 0 x = 1 := by simp [multiplier, point, chi, upper]
  rw [h0] at hprod
  have hn : conj (multiplier q b B r x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, hprod, map_one] :
      conj (multiplier q b B r x) * conj (multiplier q b B (-r) (x + point b r)) = 1)
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, ← map_mul, hprod, map_one, one_mul, ← mul_assoc,
    mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow, norm_multiplier,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem translate_term (n q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (f : E → ℂ)
    (hf : ∀ r x, f (x + point b r) = multiplier q b B r x * f x) (z x : E) (r : ι → ℤ) :
    kernelTerm n q b B z x r * f x * (Real.exp (-π*q*‖x‖^2) : ℂ) =
    (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪x + point b r, z⟫_ℂ) *
      f (x + point b r) * (Real.exp (-π*q*‖x + point b r‖^2) : ℂ) := by
  rw [← kernelTerm_hermitian, kernelTerm, point_neg, sub_neg_eq_add, map_mul, map_mul,
    map_pow, map_natCast, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    map_natCast, inner_conj_symm, hf]
  linear_combination ((q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪x + point b r, z⟫_ℂ) * f x) *
    conj_inverse q hB r x

variable [MeasurableSpace E] [BorelSpace E]

omit [LinearOrder ι] in
theorem integral_periodization (b : Basis ι ℝ E) (ν : Measure E) [ν.IsAddHaarMeasure]
    (f : E → ℂ) (hint : Integrable f ν) :
    (∫ x in ZSpan.fundamentalDomain b, ∑' r, f (x + point b r) ∂ν) = ∫ x, f x ∂ν := by
  let Γ := Submodule.span ℤ (Set.range b)
  let S := ZSpan.fundamentalDomain b
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  letI := countable_span b
  letI : MeasurableVAdd Γ E := inferInstanceAs (MeasurableVAdd Γ.toAddSubgroup E)
  letI : VAddInvariantMeasure Γ E ν := inferInstanceAs (VAddInvariantMeasure Γ.toAddSubgroup E ν)
  have hS : IsAddFundamentalDomain Γ S ν := (fundamental_domain b ν).1
  have hi (a : Γ) : Integrable (fun x => f (a +ᵥ x)) (ν.restrict S) :=
    (((measurePreserving_add_left ν (a : E)).integrable_comp hint.aestronglyMeasurable).mpr
      hint).integrableOn
  have hs : Summable (fun a : Γ => ∫ x in S, ‖f (a +ᵥ x)‖ ∂ν) := by
    have hh : Integrable (fun x => ‖f x‖) (Measure.sum fun a : Γ => ν.restrict (a +ᵥ S)) := by
      rw [hS.sum_restrict_of_ac (by rfl : ν ≪ ν)]
      exact hint.norm
    refine (hasSum_integral_measure hh).summable.congr fun a => ?_
    exact (measurePreserving_add_left ν (a : E)).setIntegral_image_emb
      (measurableEmbedding_addLeft _) _ _
  have he (x : E) : (∑' r, f (x + point b r)) = ∑' a : Γ, f (a +ᵥ x) := by
    rw [← (pointEquiv b).toEquiv.tsum_eq]
    refine tsum_congr fun r => ?_
    change f _ = f ((pointEquiv b r : E) + x)
    rw [coe_pointEquiv, add_comm]
  simp_rw [he]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm.trans
    (hS.integral_eq_tsum'' f hint).symm

/-- The lattice kernel unfolds to the ambient Gaussian integral. -/
theorem unfold_kernel (n q : ℕ) (b : Basis ι ℝ E) {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (ν : Measure E) [ν.IsAddHaarMeasure]
    (f : E → ℂ) (hf : ∀ r x, f (x + point b r) = multiplier q b B r x * f x)
    (z : E) (hint : Integrable (fun x =>
      (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪x, z⟫_ℂ) * f x *
        (Real.exp (-π*q*‖x‖^2) : ℂ)) ν) :
    (∫ x in ZSpan.fundamentalDomain b, kernel n q b B z x * f x *
        (Real.exp (-π*q*‖x‖^2) : ℂ) ∂ν) =
      ∫ x, (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪x, z⟫_ℂ) * f x *
        (Real.exp (-π*q*‖x‖^2) : ℂ) ∂ν := by
  rw [← integral_periodization b ν _ hint]
  simp_rw [kernel, ← tsum_mul_right, translate_term n q hB f hf]

end

end SedenionicHopf.PolarizedUnfolding
