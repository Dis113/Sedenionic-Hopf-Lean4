import SedenionicHopf.HopfTailBound
import SedenionicHopf.OuterProjectionFourier
import SedenionicHopf.OuterTreePlancherel

/-!
# Outer Fourier tails and total packet energy for Theorem 20.19
-/

namespace SedenionicHopf.HopfTail

open EuclideanWirtinger Finset MeasureTheory Filter OuterProjectionFourier
open scoped Real RealInnerProductSpace FourierTransform

noncomputable section

variable {n : ℕ}
local notation "E" => Source n

local notation "L²" => Lp ℂ 2 (volume : Measure E)

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterTree.integral_sq from SedenionicHopf.OuterTreePlancherel

/-- The normalized weighted spectrum controls the true L² Fourier
projection tails. The global estimate comes from (patchglobal33). -/
theorem outertail34 (hn : 2 ≤ n) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r l V : ℝ} {s : Finset ι} {θ : ι → E}
      {f : L²} {Φ : E → ℂ},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R → 1 ≤ l → l ≤ 2 → 0 < V →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      Integrable Φ → (∀ ξ, 2*R < ‖ξ‖ → 𝓕 Φ ξ = 0) →
      SliceBands.weighted l Φ ≤ H * V * R^4 →
      (∀ᵐ ξ, ‖fourier f ξ‖^2 = Real.exp (π*r^2/l) / R^4 * ‖𝓕 Φ ξ‖^2) →
      (∑ i ∈ s, ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ C*V := by
  obtain ⟨K,hK,h⟩ := HopfTailBound.test hn hM
  refine ⟨K*H+1,by positivity,?_⟩
  intro ι R r l V s θ f Φ hR hr hr' hl hl' hV hθ hsep hi hs hw hf
  have hR' := zero_lt_one.trans_le hR
  have he (i : ι) : (∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) =
      (∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, Real.exp (π*r^2/l) * ‖𝓕 Φ ξ‖^2) / R^4 := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf] with ξ hξ
    rw [hξ,div_mul_eq_mul_div]
  simp_rw [he,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (h hR hr hr' hl hl' hθ hsep hi hs).trans
    ((mul_le_mul_of_nonneg_left hw hK.le).trans ?_)
  linarith only [mul_nonneg hV.le (pow_nonneg hR'.le 4)]

/-- A cap lies in its own outward half-space. Since the cutoffs have
modulus at most one, Plancherel transfers the tail estimate directly to
the total packet energy. -/
theorem energy {ι : Type} {R r M : ℝ} {s : Finset ι} {θ : ι → E}
    {m : ι → E → ℝ} {a : ι → L²} {f : L²}
    (hR : 1 ≤ R)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → |⟪ξ,θ i⟫ - r| ≤ M/R)
    (hm : ∀ i ∈ s, ∀ᵐ ξ, |m i ξ| ≤ 1)
    (he : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) :
    (∑ i ∈ s, ∫ x, ‖a i x‖^2) ≤ ∑ i ∈ s,
      ∫ ξ in {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2 := by
  refine sum_le_sum fun i hi => ?_
  rw [OuterTree.integral_sq,← fourier.norm_map (a i),← OuterTree.integral_sq,
    ← integral_indicator (HopfTailBound.measurable R r M (θ i))]
  refine integral_mono_ae (Lp.memLp (fourier (a i))).norm.integrable_sq
    ((Lp.memLp (fourier f)).norm.integrable_sq.indicator
      (HopfTailBound.measurable R r M (θ i))) ?_
  filter_upwards [ha i hi,hm i hi,he i hi] with ξ hx hm' he'
  by_cases hξ : fourier (a i) ξ = 0
  · rw [hξ,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hb := (abs_le.mp (hx hξ)).1
  have ht : ξ ∈ {ξ | r-(M+2)/R ≤ ⟪ξ,θ i⟫} := by
    change r-(M+2)/R ≤ ⟪ξ,θ i⟫
    rw [add_div]
    linarith only [hb,div_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hR)]
  rw [Set.indicator_of_mem ht,he',norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hm') _

end
end SedenionicHopf.HopfTail
