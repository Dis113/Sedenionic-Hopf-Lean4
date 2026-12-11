import SedenionicHopf.MetricDiscrepancy

/-!
# Recovering the metric modes from directional estimates

Polarize the error after subtracting all rank-one terms. This preserves
the leading coefficient when the errors are estimated entry by entry.
-/

namespace SedenionicHopf.QuadraticMatrix

open Complex EuclideanWirtinger ProjectiveHolomorphic ProjectiveMetric MetricDiscrepancy
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {n d : ℕ} {ι : Type*}

private theorem polar_bound (B : Source n → Source n →L[ℂ] ℂ)
    (hs : ∀ u w, B u w = conj (B w u)) {ε : ℝ}
    (h : ∀ v : Source n, ‖v‖ ≤ 1 → ‖B v v‖ ≤ ε)
    (u w : Source n) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖B u w‖ ≤ 4 * ε := by
  have hadd (a b c : Source n) : B (a + b) c = B a c + B b c := by
    rw [hs, map_add, map_add, ← hs, ← hs]
  have hsub (a b c : Source n) : B (a - b) c = B a c - B b c := by
    rw [hs, map_sub, map_sub, ← hs, ← hs]
  have hsmul (a : ℂ) (b c : Source n) : B (a • b) c = conj a * B b c := by
    rw [hs, map_smul, smul_eq_mul, map_mul, ← hs]
  have hq (v : Source n) (hv : ‖v‖ ≤ 2) : ‖B v v‖ ≤ 4 * ε := by
    have hv' : ‖(2 : ℂ)⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_ofNat]
      linarith
    have he := h _ hv'
    rw [hsmul, map_smul, smul_eq_mul, norm_mul, norm_conj, norm_mul,
      norm_inv, norm_ofNat] at he
    linarith
  have hp (v : Source n) (hv : ‖v‖ ≤ 1) :
      ‖B (u+v) (u+v) - B (u-v) (u-v)‖ ≤ 4 * ε + 4 * ε :=
    (norm_sub_le _ _).trans (add_le_add
      (hq _ ((norm_add_le u v).trans (by linarith)))
      (hq _ ((norm_sub_le u v).trans (by linarith))))
  have he : 4 * B u w = (B (u+w) (u+w) - B (u-w) (u-w)) -
      I * (B (u+I • w) (u+I • w) - B (u-I • w) (u-I • w)) := by
    simp only [hadd, hsub, hsmul, map_add, map_sub, map_smul, smul_eq_mul, conj_I]
    linear_combination (2 * B u w - 2 * B w u) * Complex.I_sq
  have hi : ‖I • w‖ ≤ 1 := by simpa only [norm_smul, norm_I, one_mul] using hw
  have hh : ‖4 * B u w‖ ≤ (4 * ε + 4 * ε) + (4 * ε + 4 * ε) := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (hp w hw) ?_)
    rw [norm_mul, norm_I, one_mul]
    exact hp _ hi
  rw [norm_mul, norm_ofNat] at hh
  linarith

private def modes (s : Finset ι) (v : ι → Source n) (a : ι → ℝ) (u : Source n) :
    Source n →L[ℂ] ℂ := ∑ i ∈ s, ((a i : ℂ) * conj ⟪v i,u⟫_ℂ) • innerSL ℂ (v i)

private theorem modes_apply (s : Finset ι) (v : ι → Source n) (a : ι → ℝ)
    (u w : Source n) :
    modes s v a u w = ∑ i ∈ s, (a i : ℂ) * conj ⟪v i,u⟫_ℂ * ⟪v i,w⟫_ℂ := by
  simp only [modes, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rfl

private theorem modes_symm (s : Finset ι) (v : ι → Source n) (a : ι → ℝ)
    (u w : Source n) : modes s v a u w = conj (modes s v a w u) := by
  rw [modes_apply, modes_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, conj_ofReal, starRingEnd_self_apply]
  ring

private theorem modes_diag (s : Finset ι) (v : ι → Source n) (a : ι → ℝ)
    (u : Source n) : modes s v a u u = ((∑ i ∈ s, a i * ‖⟪v i,u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [modes_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

/-- Matrix of a single rank-one term in the coordinate basis. -/
def amplitude (a : ℝ) (v : Source n) (j k : Fin n) : ℂ := (a : ℂ) * v j * conj (v k)

theorem amplitude_sq (a : ℝ) (v : Source n) :
    ∑ j, ∑ k, ‖amplitude a v j k‖ ^ 2 = a ^ 2 * (‖v‖ ^ 2) ^ 2 := by
  simp only [amplitude, norm_mul, norm_conj, norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [PiLp.norm_sq_eq_of_L2 _ v]
  ring

theorem entry {f : Source n → Projectivization ℂ (Source d)} {x : Source n}
    (hf : HasHolomorphicLiftAt f x) (s : Finset ι) (v : ι → Source n) (a : ι → ℝ)
    {ε : ℝ} (h : ∀ u : Source n, ‖u‖ ≤ 1 →
      |projectiveDirectionalMetric f x u - ‖u‖ ^ 2 -
        ∑ i ∈ s, a i * ‖⟪v i,u⟫_ℂ‖ ^ 2| ≤ ε) (j k : Fin n) :
    ‖form f x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) -
      ∑ i ∈ s, amplitude (a i) (v i) j k‖ ≤ 4 * ε := by
  let B (u : Source n) := form f x u - modes s v a u
  have hs (u w : Source n) : B u w = conj (B w u) := by
    simp only [B, ContinuousLinearMap.sub_apply, map_sub]
    rw [form_conj_symm hf u w, modes_symm s v a u w]
  have hd (u : Source n) (hu : ‖u‖ ≤ 1) : ‖B u u‖ ≤ ε := by
    unfold B
    rw [ContinuousLinearMap.sub_apply, form_self hf, modes_diag,
      ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs]
    exact h u hu
  have he := polar_bound B hs hd (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    (by simp) (by simp)
  simpa [B, modes_apply, EuclideanSpace.inner_single_right, amplitude] using he

end
end SedenionicHopf.QuadraticMatrix
