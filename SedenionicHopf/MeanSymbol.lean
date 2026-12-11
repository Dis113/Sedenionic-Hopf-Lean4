import SedenionicHopf.WindowSymbol

/-!
# Scalar Fourier commutator for the first moment

The trace involves only the two real second derivatives in each
complex coordinate. Retaining the exact complex coefficients lets
us apply integrable convolution kernels after frequency localization.
-/

namespace SedenionicHopf.MeanSymbol

open MeasureTheory EuclideanWirtinger Metric Complex WindowSymbol
open scoped Real FourierTransform ContDiff ENat RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {T : ℝ} {U v : Source n → ℝ}

def hat (U v : Source n → ℝ) (ξ : Source n) : ℂ :=
  𝓕 (fun x => (↑(U x * v x) : ℂ)) ξ

def trace (U v : Source n → ℝ) (x : Source n) : ℂ :=
  ∑ j : Fin n, entry U v j j x

def D (u : Source n) (U : Source n → ℝ) (x : Source n) : ℝ :=
  fderiv ℝ U x u

abbrev Axis (n : ℕ) := Fin n × Bool

def axis (i : Axis n) : Source n := if i.2 then I • e i.1 else e i.1

theorem axis_norm (i : Axis n) : ‖axis i‖ ≤ 1 := by
  unfold axis
  split <;> simp [norm_smul, e]

private theorem transform_trace (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ : Source n) :
    𝓕 (trace U v) ξ = ∑ j, 𝓕 (entry U v j j) ξ := by
  simp only [trace, Real.fourierIntegral_eq, Finset.smul_sum]
  rw [integral_finset_sum]
  intro j _
  obtain ⟨h,hc⟩ := entry_regular hU.1 hU.2.1 hU.2.2 hv j j
  exact (Real.fourierIntegral_convergent_iff ξ).mpr
    (h.continuous.integrable_of_hasCompactSupport hc)

private def error (U v : Source n → ℝ) (ξ u : Source n) : ℂ :=
  -(π : ℂ) * I * (⟪ξ,u⟫ : ℝ) * hat (D u U) v ξ + (1/4 : ℂ) * hat (D u (D u U)) v ξ

open private twice m WindowSymbol.D WindowSymbol.hat mix transform_entry second_eq
  symbol lead from SedenionicHopf.WindowSymbol

private theorem mixed (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ u w : Source n) :
    WindowSymbol.hat U (WindowSymbol.D u (WindowSymbol.D w v)) ξ =
      WindowSymbol.hat U (WindowSymbol.D w (WindowSymbol.D u v)) ξ := by
  unfold WindowSymbol.hat
  congr 1
  funext x
  rw [second_eq hs hv, second_eq hs hv]
  by_cases hx : x ∈ tsupport U
  · have hv₂ : ContDiffAt ℝ 2 v x :=
      (hv.contDiffAt (isOpen_ball.mem_nhds (hs hx))).of_le
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    rw [hv₂.isSymmSndFDerivAt (by norm_num) u w]
  · simp [image_eq_zero_of_nmem_tsupport hx]

private theorem diagonal (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ : Source n) (j : Fin n) :
    𝓕 (entry U v j j) ξ = -(π : ℂ)^2 * (‖ξ j‖ : ℂ)^2 * hat U v ξ +
      ∑ b : Bool, error U v ξ (axis (j,b)) := by
  have hj : (‖ξ j‖ : ℂ)^2 = ξ j * conj (ξ j) := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
  change 𝓕 (entry U v j j) ξ =
    -(π : ℂ)^2 * (‖ξ j‖ : ℂ)^2 * WindowSymbol.hat U v ξ + _
  rw [hj, ← mul_assoc, ← symbol, transform_entry hU.1 hU.2.1 hU.2.2 hv,
    mixed hU.2.2 hv ξ (I • e j) (e j), Fintype.sum_bool]
  simp only [axis, Bool.false_eq_true, if_false, if_true, mix, neg_one_mul,
    add_neg_cancel, mul_zero, add_zero, lead, twice hU.1 hU.2.1 hU.2.2 hv, m,
    error, show @D n = @WindowSymbol.D n from rfl, show @hat n = @WindowSymbol.hat n from rfl]
  ring

/-- Fourier identity for the unnormalized windowed trace. The two
remainder terms involve one and two derivatives of the window. -/
theorem identity (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ : Source n) :
    𝓕 (trace U v) ξ = -(π : ℂ)^2 * (‖ξ‖ : ℂ)^2 * hat U v ξ +
      ∑ i : Axis n, (-(π : ℂ) * I * (⟪ξ,axis i⟫ : ℝ) * hat (D (axis i) U) v ξ +
        (1/4 : ℂ) * hat (D (axis i) (D (axis i) U)) v ξ) := by
  have he : (‖ξ‖ : ℂ)^2 = ∑ j, (‖ξ j‖ : ℂ)^2 := by
    rw [← ofReal_pow, PiLp.norm_sq_eq_of_L2, ofReal_sum]
    simp only [ofReal_pow]
  rw [transform_trace hU hv, Fintype.sum_prod_type]
  simp_rw [diagonal hU hv ξ]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, he]
  rfl

end
end SedenionicHopf.MeanSymbol
