import SedenionicHopf.SlopeTaylor
import SedenionicHopf.ShellScales
import SedenionicHopf.PolarizedSpan

/-!
# The slope identity at a sharp lattice test

It suffices to know the one-sided Poisson bound near scale one.
Local finiteness keeps the longer vectors in the nonpositive range
after a small change of scale. Discard those terms before taking the
derivative. Only the origin and a finite sum over the shortest shell
remain, avoiding any differentiation of an infinite series.
-/

namespace SedenionicHopf.KissingSlope

open Set Filter Metric EuclideanWirtinger FourierPositive PolarizedMultiplier
open scoped Topology FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type*} {r : ℝ → ℝ} {μ : ℝ}

private theorem longer (x : ι → Source n) (o : ι) (s : Finset ι)
    (hmin : ∀ i, i ≠ o → Real.sqrt μ ≤ ‖x i‖)
    (hs : ∀ i, i ∈ s ↔ i ≠ o ∧ ‖x i‖ = Real.sqrt μ)
    (hfin : {i | ‖x i‖ ≤ 2 * Real.sqrt μ}.Finite) :
    ∀ᶠ t : ℝ in 𝓝 1, ∀ i, i ≠ o → i ∉ s → Real.sqrt μ ≤ t * ‖x i‖ := by
  have hu : ∀ᶠ t : ℝ in 𝓝 1, ∀ i ∈ {i | ‖x i‖ ≤ 2 * Real.sqrt μ},
      i ≠ o → i ∉ s → Real.sqrt μ ≤ t * ‖x i‖ := by
    apply hfin.eventually_all.mpr
    intro i _
    by_cases hi : i ≠ o ∧ i ∉ s
    · have hl := lt_of_le_of_ne (hmin i hi.1) (fun h => hi.2 ((hs i).mpr ⟨hi.1,h.symm⟩))
      have he : ∀ᶠ t : ℝ in 𝓝 1, Real.sqrt μ < t * ‖x i‖ :=
        continuousAt_const.eventually_lt (continuousAt_id.mul continuousAt_const)
          (by simpa using hl)
      exact he.mono fun _ h _ _ => h.le
    · exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  filter_upwards [hu, lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)] with t ht ht'
  intro i hi hi'
  by_cases h : ‖x i‖ ≤ 2 * Real.sqrt μ
  · exact ht i h hi hi'
  · have hh : 1 / 2 < t := ht'
    nlinarith [mul_le_mul_of_nonneg_right hh.le (norm_nonneg (x i))]

private theorem truncate (hμ : 0 < μ) (hr : ∀ u, 1 ≤ u → r u ≤ 0)
    (x : ι → Source n) (o : ι) (s : Finset ι) (ho : x o = 0)
    (hs : ∀ i, i ∈ s ↔ i ≠ o ∧ ‖x i‖ = Real.sqrt μ)
    {t : ℝ} (hl : ∀ i, i ≠ o → i ∉ s → Real.sqrt μ ≤ t * ‖x i‖)
    (h : ∀ F : Finset ι, (∀ i, i ∉ F → r (t * ‖x i‖ / Real.sqrt μ) ≤ 0) →
      r 0 ≤ t ^ (2 * n) * ∑ i ∈ F, r (t * ‖x i‖ / Real.sqrt μ)) :
    r 0 ≤ t ^ (2 * n) * (r 0 + s.card * r t) := by
  classical
  let f (i : ι) := r (t * ‖x i‖ / Real.sqrt μ)
  have hle : r 0 ≤ t ^ (2 * n) * ∑ i ∈ insert o s, f i := by
    apply h
    intro i hi
    simp only [Finset.mem_insert, not_or] at hi
    exact hr _ ((one_le_div (Real.sqrt_pos.mpr hμ)).mpr (hl _ hi.1 hi.2))
  have hno : o ∉ s := fun hm => ((hs o).mp hm).1 rfl
  have he : ∑ i ∈ s, f i = ∑ _i ∈ s, r t := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show f i = r (t * ‖x i‖ / Real.sqrt μ) by rfl, ((hs i).mp hi).2,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hμ).ne']
  rw [Finset.sum_insert hno,he,Finset.sum_const,nsmul_eq_mul,
    show f o = r 0 by simp [f,ho]] at hle
  exact hle

private theorem minimum [NeZero n] (hp : 0 < r 0) (hr : r 1 ≤ 0)
    (hd : DifferentiableAt ℝ r 1) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ t : ℝ in 𝓝 1, r 0 ≤ t ^ (2 * n) * (r 0 + K * r t)) :
    r 1 = 0 ∧ K * deriv r 1 = -(2 * n * r 0) ∧ deriv r 1 < 0 ∧
      2 * n * r 0 / (-deriv r 1) = K := by
  have he : K * r 1 = 0 := by
    have h1 := h.self_of_nhds
    rw [one_pow, one_mul] at h1
    exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos hK hr) (by linarith)
  have hm : IsLocalMin (fun t : ℝ => t ^ (2*n) * (r 0 + K * r t)) 1 := by
    filter_upwards [h] with t ht
    simpa only [one_pow, one_mul, he, add_zero] using ht
  have hder := hm.hasDerivAt_eq_zero
    (((hasDerivAt_id' (1 : ℝ)).pow (2*n)).mul ((hd.hasDerivAt.const_mul K).const_add (r 0)))
  simp only [one_pow, he, add_zero, one_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hder
  have hs : K * deriv r 1 = -(2 * n * r 0) := by linarith only [hder]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hneg : K * deriv r 1 < 0 := hs.trans_lt (by exact neg_neg_of_pos (by positivity))
  have hpos : 0 < K := lt_of_le_of_ne hK (fun e => by rw [← e, zero_mul] at hneg; exact lt_irrefl _ hneg)
  have hd' : deriv r 1 < 0 := neg_of_mul_neg_right hneg hK
  refine ⟨(mul_eq_zero.mp he).resolve_left hpos.ne',hs,hd',?_⟩
  rw [div_eq_iff (neg_pos.mpr hd').ne', mul_neg, hs, neg_neg]

/-- Equation kissing33 from a one-sided dilation inequality. Finiteness
in one closed ball is sufficient to isolate the shortest shell. -/
theorem kissing33 [NeZero n] {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hμ : 0 < μ)
    (x : ι → Source n) (o : ι) (s : Finset ι) (ho : x o = 0)
    (hmin : ∀ i, i ≠ o → Real.sqrt μ ≤ ‖x i‖)
    (hs : ∀ i, i ∈ s ↔ i ≠ o ∧ ‖x i‖ = Real.sqrt μ)
    (hfin : {i | ‖x i‖ ≤ 2 * Real.sqrt μ}.Finite)
    (hpoisson : ∀ᶠ t : ℝ in 𝓝 1, ∀ F : Finset ι,
      (∀ i, i ∉ F → r (t * ‖x i‖ / Real.sqrt μ) ≤ 0) →
      r 0 ≤ t ^ (2 * n) * ∑ i ∈ F, r (t * ‖x i‖ / Real.sqrt μ)) :
    r 1 = 0 ∧ (s.card : ℝ) * deriv r 1 = -(2 * n * r 0) ∧ deriv r 1 < 0 ∧
      2 * n * r 0 / (-deriv r 1) = s.card := by
  have hp : 0 < r 0 := by simpa only [hrad, norm_zero] using origin_pos ha h0
  have hr (u) (hu : 1 ≤ u) : r u ≤ 0 := by
    let e : Source n := EuclideanSpace.single (0 : Fin n) (1 : ℂ)
    have he : ‖u • e‖ = u := by simp [norm_smul, e, Real.norm_of_nonneg (zero_le_one.trans hu)]
    simpa only [hrad, he] using hsign (u • e) (by rwa [he])
  have hd := (SlopeTaylor.radial hrad).contDiffAt (Ioi_mem_nhds zero_lt_one)
  refine minimum (n := n) hp (hr _ le_rfl) (hd.differentiableAt (by decide))
    (Nat.cast_nonneg _) ?_
  filter_upwards [hpoisson, longer x o s hmin hs hfin] with t ht hl
  exact truncate hμ hr x o s ho hs hl ht

/-- Specialization to integer coordinates of a real lattice basis. -/
theorem lattice [NeZero n] [Fintype ι] {a : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hμ : 0 < μ)
    (b : Basis ι ℝ (Source n)) (s : Finset (ι → ℤ))
    (hmin : ∀ i, i ≠ 0 → Real.sqrt μ ≤ ‖point b i‖)
    (hs : ∀ i, i ∈ s ↔ i ≠ 0 ∧ ‖point b i‖ = Real.sqrt μ)
    (hpoisson : ∀ᶠ t : ℝ in 𝓝 1, ∀ F : Finset (ι → ℤ),
      (∀ i, i ∉ F → r (t * ‖point b i‖ / Real.sqrt μ) ≤ 0) →
      r 0 ≤ t ^ (2 * n) * ∑ i ∈ F, r (t * ‖point b i‖ / Real.sqrt μ)) :
    r 1 = 0 ∧ (s.card : ℝ) * deriv r 1 = -(2 * n * r 0) ∧ deriv r 1 < 0 ∧
      2 * n * r 0 / (-deriv r 1) = s.card := by
  refine kissing33 ha h0 hsign hrad hμ (point b) 0 s ((PolarizedSpan.point_eq_zero b 0).mpr rfl)
    hmin hs ?_ hpoisson
  have hj : Function.Injective (point b) := by
    intro i j hij
    apply (PolarizedSpan.pointEquiv b).injective
    exact Subtype.ext (by simpa only [PolarizedSpan.coe_pointEquiv] using hij)
  have h := ZSpan.setFinite_inter b
    (isBounded_closedBall (x := (0 : Source n)) (r := 2 * Real.sqrt μ))
  refine (h.preimage hj.injOn).subset ?_
  intro i hi
  exact ⟨mem_closedBall_zero_iff.mpr hi, PolarizedSpan.point_mem_span b i⟩

end
end SedenionicHopf.KissingSlope
