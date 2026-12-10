import SedenionicHopf.GaussianDensityDifference

/-!
# Real L² bounds for nonnegative Fourier majorants

Restriction to an arbitrary measurable frequency band, finite sums and
the triangle inequality keep the constants in ordinary real arithmetic.
The Parseval step below applies to smooth functions of compact support.
-/

namespace SedenionicHopf.WindowNorm

open MeasureTheory Filter EuclideanWirtinger
open scoped Real FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {A : Set (Source n)} {f g : Source n → ℝ} {a b : ℝ}

/-- A bound with explicit integrability, so a divergent integral
cannot contribute a spurious zero. -/
def Bound (A : Set (Source n)) (f : Source n → ℝ) (a : ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 ≤ f x) ∧ IntegrableOn (fun x => f x ^ 2) A ∧
    Real.sqrt (∫ x in A, f x ^ 2) ≤ a

theorem weaken (h : Bound A f a) (hab : a ≤ b) : Bound A f b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hab⟩

theorem dominate (hA : MeasurableSet A) (h : Bound A g a) (hc : Continuous f)
    (hp : ∀ x, 0 ≤ f x) (hl : ∀ x ∈ A, f x ≤ g x) : Bound A f a := by
  have hm (x) (hx : x ∈ A) := pow_le_pow_left₀ (hp x) (hl x hx) 2
  have hi : IntegrableOn (fun x => f x ^ 2) A := by
    refine h.2.2.1.mono' (hc.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hm x hx
  exact ⟨hc,hp,hi,(Real.sqrt_le_sqrt (setIntegral_mono_on hi h.2.2.1 hA hm)).trans h.2.2.2⟩

theorem scale (hb : 0 ≤ b) (hf : Bound A f a) : Bound A (fun x => b * f x) (b * a) := by
  refine ⟨continuous_const.mul hf.1,fun x => mul_nonneg hb (hf.2.1 x),?_⟩
  simp_rw [mul_pow]
  refine ⟨hf.2.2.1.const_mul _,?_⟩
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb]
  exact mul_le_mul_of_nonneg_left hf.2.2.2 hb

private theorem triangle {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hcf : AEStronglyMeasurable f μ) (hcg : AEStronglyMeasurable g μ)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (if₁ : Integrable (fun x => f x ^ 2) μ) (if₂ : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (f x + g x) ^ 2) μ ∧
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hf' := (memLp_two_iff_integrable_sq hcf).mpr if₁
  have hg' := (memLp_two_iff_integrable_sq hcg).mpr if₂
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := μ) (f := f) (g := g) (Eventually.of_forall pf)
    (Eventually.of_forall pg) (by rw [ENNReal.ofReal_ofNat]; exact hf')
    (by rw [ENNReal.ofReal_ofNat]; exact hg')
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  have hi : Integrable (fun x => 2 * (f x * g x)) μ :=
    (hf'.integrable_mul hg').const_mul _
  refine ⟨(hf'.add hg').integrable_sq,?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp_rw [show ∀ x, (f x + g x) ^ 2 = f x ^ 2 + g x ^ 2 + 2 * (f x * g x)
    from fun x => by ring]
  have hi' : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := if₁.add if₂
  rw [integral_add hi' hi, integral_add if₁ if₂,
    integral_const_mul, add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [add_right_comm _ (2 * _ * _), mul_assoc 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem add (hf : Bound A f a) (hg : Bound A g b) :
    Bound A (fun x => f x + g x) (a + b) := by
  obtain ⟨hi,hl⟩ := triangle hf.1.aestronglyMeasurable hg.1.aestronglyMeasurable
    hf.2.1 hg.2.1 hf.2.2.1 hg.2.2.1
  exact ⟨hf.1.add hg.1,fun x => add_nonneg (hf.2.1 x) (hg.2.1 x),hi,
    hl.trans (add_le_add hf.2.2.2 hg.2.2.2)⟩

theorem sum {ι : Type*} [Fintype ι] {F : ι → Source n → ℝ}
    (h : ∀ i, Bound A (F i) a) :
    Bound A (fun x => ∑ i, F i x) (Fintype.card ι * a) := by
  classical
  suffices ∀ s : Finset ι, Bound A (fun x => ∑ i ∈ s, F i x) (s.card * a) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Bound, continuous_const]
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_not_mem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm] using add (h i) ih

/-- Smooth compactly supported functions satisfy the hypotheses of
the library's inversion-based Parseval identity. -/
theorem parseval {u : Source n → ℂ} (hc : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Continuous (𝓕 u) ∧ Integrable (fun ξ => ‖𝓕 u ξ‖ ^ 2) ∧
      (∫ ξ, ‖𝓕 u ξ‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 := by
  have hi : Integrable u := hc.continuous.integrable_of_hasCompactSupport hs
  have hd (k m : ℕ) : ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ m u x‖ ≤ C := by
    have hd' : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ m u x‖) :=
      (continuous_id.norm.pow k).mul (hc.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).norm
    have hs' : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ m u x‖) :=
      (hs.iteratedFDeriv (𝕜 := ℝ) m).norm.mul_left
    obtain ⟨C,hC⟩ := IsCompact.bddAbove_image hs' hd'.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases h : x ∈ tsupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ m u x‖)
    · exact (hC ⟨x,h,rfl⟩).trans (le_max_left _ _)
    · exact (image_eq_zero_of_nmem_tsupport h).le.trans (le_max_right _ _)
  have hu : Integrable (𝓕 u) := FourierPositive.fourier_integrable ⟨u,hc,hd⟩
  exact ⟨VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hi, ParsevalL1.integrable_fourier_norm_sq hi hu,
    (ParsevalL1.integral_norm_sq_eq hc.continuous hi hu).symm⟩

end
end SedenionicHopf.WindowNorm
