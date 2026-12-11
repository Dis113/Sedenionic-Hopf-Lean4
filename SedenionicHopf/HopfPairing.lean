import SedenionicHopf.HopfTailWitness
import SedenionicHopf.SliceNeed

/-!
# Plancherel comparison for the bands of Theorem 20.19

The integral of the normalized spectrum on the thin band is exactly
the quantity used in the lower bound (need33). A nonnegative cover
bounds this integral by the physical pairing with the packet sum.
-/

namespace SedenionicHopf.HopfPairing

open MeasureTheory Filter Finset EuclideanWirtinger OuterProjectionFourier DampPlateau SliceBands
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem pairing {ι : Type} (s : Finset ι) (a : ι → L²) (f : L²) :
    (∫ x, f x * conj (∑ i ∈ s, a i x)) = ∑ i ∈ s, (inner (a i) f : ℂ) := by
  simp_rw [map_sum, Finset.mul_sum, L2.inner_def]
  rw [← integral_finset_sum s (fun i _ => L2.integrable_inner (𝕜 := ℂ) (a i) f)]
  rfl

/-- Plancherel with a nonnegative cover. Multiplier identities and
coverage only have to hold almost everywhere. -/
theorem cover {ι : Type} {s : Finset ι} {a : ι → L²} {f : L²}
    {m : ι → E → ℝ} {S : Set E} (hs : MeasurableSet S)
    (h0 : ∀ i ∈ s, ∀ᵐ ξ, 0 ≤ m i ξ)
    (hm : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (hc : ∀ᵐ ξ, ξ ∈ S → 1 ≤ ∑ i ∈ s, m i ξ) :
    (∫ ξ in S, ‖fourier f ξ‖^2) ≤ ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ := by
  let F (i : ι) (ξ : E) := (inner (fourier (a i) ξ) (fourier f ξ) : ℂ)
  have hi (i : ι) (_ : i ∈ s) : Integrable (F i) :=
    L2.integrable_inner (𝕜 := ℂ) (fourier (a i)) (fourier f)
  have ht := integrable_finset_sum s hi
  have hpair : (∫ x, f x * conj (∑ i ∈ s, a i x)) = ∫ ξ, ∑ i ∈ s, F i ξ := by
    rw [pairing,integral_finset_sum s hi]
    exact sum_congr rfl fun i _ => (fourier.inner_map_map (a i) f).symm
  rw [hpair,← integral_indicator hs]
  refine le_trans ?_ ((integral_re ht).trans_le (Complex.re_le_norm _))
  refine integral_mono_ae ((Lp.memLp (fourier f)).norm.integrable_sq.indicator hs) ht.re ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr h0,
    (ae_ball_iff s.countable_toSet).mpr hm,hc] with ξ h0' hm' hc'
  have he : (∑ i ∈ s, F i ξ) = ((∑ i ∈ s, m i ξ : ℝ) : ℂ) * (‖fourier f ξ‖^2 : ℝ) := by
    rw [Complex.ofReal_sum,Finset.sum_mul]
    refine sum_congr rfl fun i hi' => ?_
    unfold F
    rw [RCLike.inner_apply',hm' i hi',map_mul,Complex.conj_ofReal,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  change _ ≤ (∑ i ∈ s, F i ξ).re
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]
  by_cases hξ : ξ ∈ S
  · rw [Set.indicator_of_mem hξ]
    exact le_mul_of_one_le_left (sq_nonneg _) (hc' hξ)
  · rw [Set.indicator_of_not_mem hξ]
    exact mul_nonneg (sum_nonneg h0') (sq_nonneg _)

/-- Compare the unit-band integral of the rescaled test with the
quantity appearing in (need33). This identity also accounts for R⁻⁴. -/
theorem identities {R l V : ℝ} {i : ℕ} {Φ : E → ℂ} {f : L²}
    (hl : 1 ≤ l) (hi : (i:ℝ) ≤ R^2/2)
    (hf : ∀ᵐ ξ, ‖fourier f ξ‖^2 =
      Real.exp (π*(l*Real.sqrt (R^2-i))^2/l) / R^4 * ‖𝓕 Φ ξ‖^2) :
    factor R (l*Real.sqrt (R^2-i)) l = Real.exp (π*l*(R^2-i)/2)/R^2 ∧
    (∫ ξ in thin R l i, ‖fourier f ξ‖^2) / V = SliceNeed.part R l V Φ i := by
  have hp := zero_lt_one.trans_le hl
  have he : π*(l*Real.sqrt (R^2-i))^2/l = π*l*(R^2-i) := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    field_simp
    ring
  constructor
  · rw [factor,mul_comm 2 l,← div_div,he]
  · rw [integral_congr_ae (ae_restrict_of_ae hf),integral_const_mul,he,SliceNeed.part]
    ring


/-- The annular mass in (need33) can now be estimated by damping the
physical packets. This comparison also works when the input vanishes. -/
theorem part {R l V : ℝ} {j : ℕ} {Φ : E → ℂ} {f : L²}
    {ι : Type} {s : Finset ι} {a : ι → L²} {m : ι → E → ℝ}
    (hl : 1 ≤ l) (hj : (j:ℝ) ≤ R^2/2) (hv : 0 < V)
    (hf : ∀ᵐ ξ, fourier f ξ = factor R (l*Real.sqrt (R^2-j)) l * 𝓕 Φ ξ)
    (h0 : ∀ i ∈ s, ∀ ξ, 0 ≤ m i ξ)
    (hm : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (hc : ∀ ξ ∈ thin R l j, 1 ≤ ∑ i ∈ s, m i ξ) :
    SliceNeed.part R l V Φ j ≤ ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ / V := by
  let r := l*Real.sqrt (R^2-j)
  have he : ∀ᵐ ξ, ‖fourier f ξ‖^2 = Real.exp (π*r^2/l) / R^4 * ‖𝓕 Φ ξ‖^2 := by
    filter_upwards [hf] with ξ hx
    rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,DampWitness.sq_factor]
  rw [← (identities (V := V) hl hj he).2]
  exact div_le_div_of_nonneg_right
    (cover (measurableSet_thin _ _ _) (fun i hi => Eventually.of_forall (h0 i hi))
      hm (Eventually.of_forall hc)) hv.le

end
end SedenionicHopf.HopfPairing
