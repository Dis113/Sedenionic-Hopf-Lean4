import SedenionicHopf.QuadraticAverage

/-!
# Quadratic upper bounds by averaging translates

For finitely many errors, each negated by some translation, at least
one center makes their integral sum nonpositive. Apply this at every
radius to the cross terms of a finite sum of distinct characters.
-/

namespace SedenionicHopf.QuadraticModes

open Filter Metric MeasureTheory EuclideanWirtinger BallAverages
  ProjectiveHolomorphic MetricDiscrepancy QuadraticAverage
open scoped Topology ENNReal Real InnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} {n d : ℕ} {f : Source n → Projectivization ℂ (Source d)} {δ : ℝ}

/-- The translation that negates one summand preserves every other
half-period relation. Iteration eliminates all the summands. -/
theorem exists_center {X : Type*} [AddCommGroup X] (s : Finset ι) (g : ι → X → ℝ)
    (h : ∀ i ∈ s, ∃ u, ∀ x, g i (x + u) = -g i x) :
    ∃ x, ∑ i ∈ s, g i x ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := h i (Finset.mem_insert_self _ _)
    have hh (j) (hj : j ∈ s) : ∃ v, ∀ x, g j (x + v) + g j (x + v + u) =
        -(g j x + g j (x + u)) := by
      obtain ⟨v,hv⟩ := h j (Finset.mem_insert_of_mem hj)
      exact ⟨v, fun x => by rw [add_right_comm x v u, hv, hv, neg_add]⟩
    obtain ⟨x,hx⟩ := ih (fun j x => g j x + g j (x + u)) hh
    rw [Finset.sum_add_distrib] at hx
    by_cases hp : g i x + ∑ j ∈ s, g j x ≤ 0
    · exact ⟨x,by rwa [Finset.sum_insert hi]⟩
    refine ⟨x + u, ?_⟩
    rw [Finset.sum_insert hi, hu]
    linarith

private theorem local_integrable (T : ℝ) {g : Source n → ℝ} (hg : Continuous g) :
    IntegrableOn g (ball 0 T) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

/-- At every positive radius a center attains at most the constant term
of a pointwise upper bound plus a finite sum of antiperiodic functions. -/
theorem radius_le (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (g : ι → Source n → ℝ) (hc : ∀ i ∈ s, Continuous (g i))
    (hp : ∀ i ∈ s, ∃ u, ∀ x, g i (x + u) = -g i x)
    (h : ∀ x, hs f x ^ 2 ≤ δ + ∑ i ∈ s, g i x) {T : ℝ} (hT : 0 < T) :
    minimalAverage f T ≤ ENNReal.ofReal (Real.sqrt δ) := by
  let U := ball (0 : Source n) T
  let F (i) (c : Source n) := ∫ y in U, g i (c + y)
  have ht (i) (hi : i ∈ s) : ∃ u, ∀ c, F i (c + u) = -F i c := by
    obtain ⟨u,hu⟩ := hp i hi
    refine ⟨u,fun c => ?_⟩
    unfold F
    simp_rw [add_right_comm c u, hu, integral_neg]
  obtain ⟨c,he⟩ := exists_center s F ht
  have hc' : Continuous (hs f) :=
    continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => hf x))
  have hi : IntegrableOn (fun y => hs f (c + y) ^ 2) U :=
    local_integrable T ((hc'.comp (continuous_const.add continuous_id)).pow 2)
  have hj (i) (hi : i ∈ s) : IntegrableOn (fun y => g i (c + y)) U :=
    local_integrable T ((hc i hi).comp (continuous_const.add continuous_id))
  have hsum : IntegrableOn (fun y => ∑ i ∈ s, g i (c + y)) U :=
    integrable_finset_sum s hj
  have hδ : IntegrableOn (fun _ => δ) U :=
    integrableOn_const.mpr (.inr measure_ball_lt_top)
  have hh := setIntegral_mono_on hi (hδ.add hsum) measurableSet_ball (fun x _ => h (c + x))
  refine le_trans (iInf_le _ c) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  rw [Measure.addHaar_real_ball_center volume c T,
    ← ProjectiveTranslation.integral_ball_translate (fun x => hs f x ^ 2),
    div_le_iff₀ (volume_real_ball_pos _ hT), mul_comm δ]
  refine hh.trans ?_
  change (∫ x in U, δ + ∑ i ∈ s, g i (c + x)) ≤ volume.real U * δ
  rw [integral_add hδ hsum, integral_finset_sum s hj, setIntegral_const, smul_eq_mul]
  exact add_le_of_nonpos_right he

private theorem cost_of_sum (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (g : ι → Source n → ℝ) (hc : ∀ i ∈ s, Continuous (g i))
    (hp : ∀ i ∈ s, ∃ u, ∀ x, g i (x + u) = -g i x)
    (h : ∀ x, hs f x ^ 2 ≤ δ + ∑ i ∈ s, g i x) :
    cost n d ≤ ENNReal.ofReal (Real.sqrt δ) := by
  have ht : Tendsto (fun _ : ℝ => ENNReal.ofReal (Real.sqrt δ)) atTop
      (𝓝 (ENNReal.ofReal (Real.sqrt δ))) := tendsto_const_nhds
  refine le_trans (iInf_le _ ⟨f,hf⟩) ?_
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact radius_le hf s g hc hp h hT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def crossTerm (φ : ι → Source n →L[ℝ] ℝ) (A : ι → E) (p : ι × ι) (x : Source n) : ℝ :=
  (Complex.exp (Complex.I * ((φ p.2 x - φ p.1 x : ℝ) : ℂ)) * ⟪A p.1,A p.2⟫_ℂ).re

private theorem expand [DecidableEq ι] (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ)
    (A : ι → E) (x : Source n) :
    ‖∑ i ∈ s, Complex.exp (Complex.I * (φ i x : ℂ)) • A i‖ ^ 2 =
    (∑ i ∈ s, ‖A i‖ ^ 2) +
      ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), crossTerm φ A p x := by
  let v (i) := Complex.exp (Complex.I * (φ i x : ℂ)) • A i
  have he (i j) : (⟪v i,v j⟫_ℂ).re = crossTerm φ A (i,j) x := by
    simp only [v, crossTerm, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, Complex.ofReal_sub]
    rw [show Complex.I * (φ j x : ℂ) + -Complex.I * (φ i x : ℂ) =
      Complex.I * ((φ j x : ℂ) - (φ i x : ℂ)) by ring]
  have hd (i) : crossTerm φ A (i,i) x = ‖A i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp [crossTerm, RCLike.re_to_complex]
  have hm : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ p ∈ s ×ˢ s, crossTerm φ A p x := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, Finset.sum_product]
    simp only [RCLike.re_to_complex, inner_sum, Complex.re_sum, he]
  rw [hm, ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1 = p.2)]
  congr 1
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq, if_pos hi, hd]

private theorem shift {u v : Source n →L[ℝ] ℝ} (h : u ≠ v) :
    ∃ t, v t - u t = π := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt ContinuousLinearMap.ext h)
  refine ⟨(π / (v x - u x)) • x, ?_⟩
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hx))]

private theorem negate (φ : ι → Source n →L[ℝ] ℝ) (A : ι → E) (p : ι × ι)
    {t} (ht : φ p.2 t - φ p.1 t = π) (x) :
    crossTerm φ A p (x + t) = -crossTerm φ A p x := by
  rw [crossTerm, crossTerm, map_add, map_add, add_sub_add_comm, ht, Complex.ofReal_add,
    mul_add, Complex.exp_add, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I,
    mul_neg_one, neg_mul, Complex.neg_re]

private theorem cost_le_pair (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ) (A B : ι → E)
    (hinj : Set.InjOn φ ↑s)
    (h : ∀ x, hs f x ^ 2 ≤ (‖∑ i ∈ s, Complex.exp (Complex.I * (φ i x : ℂ)) • A i‖ ^ 2 +
       ‖∑ i ∈ s, Complex.exp (Complex.I * (φ i x : ℂ)) • B i‖ ^ 2) / 2 + δ) :
    cost n d ≤ ENNReal.ofReal (Real.sqrt
      (((∑ i ∈ s, ‖A i‖ ^ 2) + ∑ i ∈ s, ‖B i‖ ^ 2) / 2 + δ)) := by
  classical
  let S := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let g (p : ι × ι) (x : Source n) := (crossTerm φ A p x + crossTerm φ B p x) / 2
  refine cost_of_sum hf S g ?_ ?_ ?_
  · intro p _
    unfold g crossTerm
    fun_prop
  · intro p hp
    obtain ⟨hij,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    obtain ⟨t,ht⟩ := shift (mt (hinj hi hj) hne)
    refine ⟨t,fun x => ?_⟩
    unfold g
    rw [negate φ A p ht, negate φ B p ht, ← neg_add, neg_div]
  · intro x
    refine (h x).trans_eq ?_
    rw [expand, expand]
    unfold g S
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    ring

/-- Orthogonality bound for a finite family of distinct characters with
coefficients in any complex inner product space. -/
theorem cost_le (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ) (A : ι → E)
    (hinj : Set.InjOn φ ↑s)
    (h : ∀ x, hs f x ^ 2 ≤ ‖∑ i ∈ s, Complex.exp (Complex.I * (φ i x : ℂ)) • A i‖ ^ 2 + δ) :
    cost n d ≤ ENNReal.ofReal (Real.sqrt ((∑ i ∈ s, ‖A i‖ ^ 2) + δ)) := by
  have hh (a : ℝ) : (a + a) / 2 = a := by ring
  simpa only [hh] using cost_le_pair (δ := δ) hf s φ A A hinj (fun x => by rw [hh]; exact h x)

private def flatten (A : Fin n → Fin n → ℂ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  (WithLp.equiv 2 ((Fin n × Fin n) → ℂ)).symm fun p => A p.1 p.2

private theorem flatten_sq (A : Fin n → Fin n → ℂ) :
    ‖flatten A‖ ^ 2 = ∑ j, ∑ k, ‖A j k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

private theorem flatten_sum (s : Finset ι) (A : ι → Fin n → Fin n → ℂ) (w : ι → ℂ) :
    ‖∑ i ∈ s, w i • flatten (A i)‖ ^ 2 = ∑ j, ∑ k, ‖∑ i ∈ s, w i * A i j k‖ ^ 2 := by
  have h : (∑ i ∈ s, w i • flatten (A i)) = flatten (fun j k => ∑ i ∈ s, w i * A i j k) := by
    ext p
    change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n × Fin n => ℂ) p)
      (∑ i ∈ s, w i • flatten (A i)) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [h, flatten_sq]

/-- Matrix-valued specialization, with the Hilbert–Schmidt sum written out. -/
theorem cost_le_matrix (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ) (A : ι → Fin n → Fin n → ℂ)
    (hinj : Set.InjOn φ ↑s)
    (h : ∀ x, hs f x ^ 2 ≤ (∑ j, ∑ k,
      ‖∑ i ∈ s, Complex.exp (Complex.I * (φ i x : ℂ)) * A i j k‖ ^ 2) + δ) :
    cost n d ≤ ENNReal.ofReal (Real.sqrt ((∑ i ∈ s, ∑ j, ∑ k, ‖A i j k‖ ^ 2) + δ)) := by
  simp_rw [← flatten_sq]
  refine cost_le hf s φ (fun i => flatten (A i)) hinj (fun x => ?_)
  rw [flatten_sum]
  exact h x

private theorem cos_bound (s : Finset ι) (a : ι → ℂ) (u : ι → ℝ) :
    ‖∑ i ∈ s, (Real.cos (u i) : ℂ) * a i‖ ^ 2 ≤
      (‖∑ i ∈ s, Complex.exp (Complex.I * (u i : ℂ)) * a i‖ ^ 2 +
      ‖∑ i ∈ s, Complex.exp (Complex.I * (u i : ℂ)) * conj (a i)‖ ^ 2) / 2 := by
  let X := ∑ i ∈ s, Complex.exp (Complex.I * (u i : ℂ)) * a i
  let Y := ∑ i ∈ s, Complex.exp (Complex.I * (u i : ℂ)) * conj (a i)
  have he : (∑ i ∈ s, (Real.cos (u i) : ℂ) * a i) = (X + conj Y) / 2 := by
    unfold X Y
    rw [map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_cos, Complex.cos, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]
    ring_nf
  rw [he, norm_div, Complex.norm_ofNat]
  have hh := norm_add_le X (conj Y)
  rw [Complex.norm_conj] at hh
  refine le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hh
    (by norm_num : (0 : ℝ) ≤ 2)) 2) ?_
  change ((‖X‖ + ‖Y‖) / 2) ^ 2 ≤ (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2
  nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]

/-- Cosine modes require no pairing assumption on the index set. Take
the mean of two exponential estimates with conjugate coefficients. -/
theorem cost_le_cos (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ) (A : ι → Fin n → Fin n → ℂ)
    (hinj : Set.InjOn φ ↑s)
    (h : ∀ x, hs f x ^ 2 ≤ (∑ j, ∑ k,
      ‖∑ i ∈ s, (Real.cos (φ i x) : ℂ) * A i j k‖ ^ 2) + δ) :
    cost n d ≤ ENNReal.ofReal (Real.sqrt ((∑ i ∈ s, ∑ j, ∑ k, ‖A i j k‖ ^ 2) + δ)) := by
  let B := fun i j k => conj (A i j k)
  have hh (a : ℝ) : (a + a) / 2 = a := by ring
  have hb (i) : ‖flatten (B i)‖ ^ 2 = ‖flatten (A i)‖ ^ 2 := by
    simp only [flatten_sq, B, Complex.norm_conj]
  have hpair := cost_le_pair (δ := δ) hf s φ (fun i => flatten (A i)) (fun i => flatten (B i))
    hinj
  simp only [hb, hh, flatten_sq] at hpair
  apply hpair
  intro x
  rw [flatten_sum, flatten_sum]
  refine (h x).trans (add_le_add_right ?_ _)
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun k _ => cos_bound s (fun i => A i j k) (fun i => φ i x)

end
end SedenionicHopf.QuadraticModes
