import SedenionicHopf.PolarizedCell
import SedenionicHopf.PolarizedKernel
import SedenionicHopf.LogDiagonalBound

/-!
# From a finite holomorphic decomposition of the diagonal to a metric bound

Only the real diagonal of the kernel is needed here. Each summand has
unit weighted mass. Integrating the equality determines their number.
The normalized lift then has periodic logarithmic error and its metric
is bounded by the second derivative estimate on the diagonal.
-/

namespace SedenionicHopf.PolarizedDiagonal

open Filter MeasureTheory EuclideanWirtinger PeriodicPotential
  PolarizedKernel DirectionalFubiniStudy
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n m q : ℕ}
  {b : Basis ι ℝ (Source n)} {B : ι → ι → ℤ}

/-- A finite collection of entire functions, each normalized on the cell,
whose squared norms sum to the diagonal. The size is unspecified. -/
def HasDecomposition (q : ℕ) (b : Basis ι ℝ (Source n)) (B : ι → ι → ℤ)
    (S : Set (Source n)) : Prop :=
  ∃ (m : ℕ) (F : Source n → Source m), Differentiable ℂ F ∧
    (∀ z, (kernel n q b B z z).re = ‖F z‖ ^ 2) ∧
    ∀ j : Fin m, (∫ z in S, Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * ‖F z j‖ ^ 2) = 1

theorem count_sections {S : Set (Source n)} (hq : 0 < q)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1) {F : Source n → Source m}
    (he : ∀ z, (kernel n q b B z z).re = ‖F z‖ ^ 2)
    (hm : ∀ j : Fin m, (∫ z in S, Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * ‖F z j‖ ^ 2) = 1) :
    m = q ^ n := by
  let g (j : Fin m) (z : Source n) := Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * ‖F z j‖ ^ 2
  have hi (j : Fin m) : IntegrableOn (g j) S := by
    by_contra hh
    exact one_ne_zero ((hm j).symm.trans (integral_undef hh))
  have hs (z : Source n) : (∑ j, g j z) = (q : ℝ) ^ n * normalizedDiagonal n q b B z := by
    rw [← weighted_diagonal_re n hq b B, he, PiLp.norm_sq_eq_of_L2 _ (F z), Finset.mul_sum]
  have hh : (m : ℝ) = (q : ℝ) ^ n := by
    calc
      _ = ∑ j : Fin m, ∫ z in S, g j z := by
        simp only [g, hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = ∫ z in S, ∑ j, g j z := (integral_finset_sum _ (fun j _ => hi j)).symm
      _ = _ := by simp_rw [hs, integral_const_mul, ht, mul_one]
  exact_mod_cast hh

/-- The normalization divides the lift by the square root of the number
of sections. In this gauge the error is exactly the log diagonal. -/
theorem normalize (hq : 0 < q) (G : Source n → Source (q ^ n))
    (hG : Differentiable ℂ G) (he : ∀ z, (kernel n q b B z z).re = ‖G z‖ ^ 2)
    (hp : ∀ z, 1 / 2 ≤ normalizedDiagonal n q b B z) :
    let F := fun z => (√((q : ℝ) ^ n))⁻¹ • G z
    Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
      ∀ z, error q F z = Real.log (normalizedDiagonal n q b B z) := by
  let F := fun z => (√((q : ℝ) ^ n))⁻¹ • G z
  have hw (z : Source n) :
      ‖F z‖ ^ 2 * Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) = normalizedDiagonal n q b B z := by
    have hh := weighted_diagonal_re n hq b B z
    rw [he] at hh
    dsimp only [F]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
      mul_assoc, mul_comm (‖G z‖ ^ 2), hh, inv_mul_cancel_left₀ (by positivity)]
  have h0 (z : Source n) : F z ≠ 0 := by
    intro h
    have hz := hp z
    rw [← hw, h, norm_zero] at hz
    norm_num at hz
  refine ⟨hG.const_smul _, h0, fun z => ?_⟩
  change error q F z = _
  rw [← hw, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (h0 z))) (Real.exp_pos _).ne',
    Real.log_exp, error]
  ring

theorem normalized_lift {S : Set (Source n)} (hq : 0 < q)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1)
    (hd : HasDecomposition q b B S)
    (hp : ∀ z, 1 / 2 ≤ normalizedDiagonal n q b B z) :
    ∃ F : Source n → Source (q ^ n), Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
      ∀ z, error q F z = Real.log (normalizedDiagonal n q b B z) := by
  obtain ⟨m, G, hG, he, hm⟩ := hd
  have hcount := count_sections hq ht he hm
  subst m
  exact ⟨_, normalize hq G hG he hp⟩

theorem sections_of_estimates {S : Set (Source n)} (hq : 0 < q)
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1)
    (hd : HasDecomposition q b B S)
    (hv : ContDiff ℝ 2 (normalizedDiagonal n q b B))
    (hp : ∀ z, 1 / 2 ≤ normalizedDiagonal n q b B z) {M : ℝ}
    (hM : ∀ x w, |fderiv ℝ (fderiv ℝ (normalizedDiagonal n q b B)) x w w| ≤ M * ‖w‖ ^ 2) :
    ∃ F : Source n → Source (q ^ n), Differentiable ℂ F ∧ (∀ x, F x ≠ 0) ∧
      HasCompactCell (error q F) ∧
      ∀ x u, directionalMetric F x u ≤ ((q : ℝ) + M / π) * ‖u‖ ^ 2 := by
  obtain ⟨F, hF, h0, he⟩ := normalized_lift hq ht hd hp
  refine ⟨F, hF, h0, ?_, fun x => LogDiagonalBound.directionalMetric_le hF h0 hv he (hp x) (hM x)⟩
  rw [funext he]
  exact PolarizedCell.compact_log b (normalizedDiagonal_periodic n q hB)

end
end SedenionicHopf.PolarizedDiagonal
