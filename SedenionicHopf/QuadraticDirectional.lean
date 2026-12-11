import SedenionicHopf.QuadraticTail
import SedenionicHopf.PolarizedCompetitors

/-!
# Directional error of the theta competitors for Theorem 20.2

Rescale the actual lift by the inverse square root of its degree.
The two real directions in the complex line turn the two squared
imaginary parts into the squared Hermitian pairing.
-/

namespace SedenionicHopf.QuadraticDirectional

open Filter MeasureTheory EuclideanWirtinger PolarizedMultiplier PolarizedKernel
  ProjectiveHolomorphic ProjectiveMetric PeriodicPotential
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

private theorem rescale {q : ℝ} (hq : 0 < q) {F : Source n → Source d}
    (hF : Differentiable ℂ F) (h0 : ∀ x, F x ≠ 0)
    {v : Source n → ℝ} (hv : ∀ x, error q F x = v x) :
    ∃ f : Source n → Projectivization ℂ (Source d),
      (∀ x, HasHolomorphicLiftAt f x) ∧ ∀ x u : Source n,
        lineTrace v u ((√q)⁻¹ • x) =
          4 * π * q * (projectiveDirectionalMetric f x u - ‖u‖ ^ 2) := by
  let a := (√q)⁻¹
  let G := fun x => F (a • x)
  have hd : Differentiable ℂ G := hF.comp (differentiable_id.const_smul a)
  have hn (y) (_ : y ∈ Set.univ) : G y ≠ 0 := h0 _
  let f := project G (fun x => h0 _)
  have hr (y) (hy : y ∈ Set.univ) : Projectivization.mk ℂ (G y) (hn y hy) = f y := rfl
  refine ⟨f, fun x => ⟨Set.univ,isOpen_univ,Set.mem_univ x,G,hd.differentiableOn,hn,hr⟩,
    fun x u => ?_⟩
  rw [← funext hv, lineTrace_error hF h0,
    projectiveDirectionalMetric_eq_of_lift isOpen_univ (Set.mem_univ x) hd.differentiableOn hn hr,
    PeriodicCapacity.metric_dilate hF, inv_pow, Real.sq_sqrt hq.le]
  unfold a
  field_simp
  ring

private theorem divide {C q e D A : ℝ} (hq : 0 < q)
    (h : |4 * π * q * D - 4 * π * q * A| ≤ C * q * e + C * q * e) :
    |D - A| ≤ C / (2 * π) * e := by
  have hp : 0 < 4 * π * q := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h
  apply le_of_mul_le_mul_left _ hp
  refine h.trans_eq ?_
  have := Real.pi_pos
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : ℝ}

private theorem split_mode (q e c t : ℝ) (w u : Source n) :
    -(2 * π * q) ^ 2 * e * c * t * (⟪w, u⟫_ℂ).im ^ 2 +
      -(2 * π * q) ^ 2 * e * c * t * (⟪w, Complex.I • u⟫_ℂ).im ^ 2 =
      4 * π * q * ((-π * q * e * c) * t * ‖⟪w, u⟫_ℂ‖ ^ 2) := by
  rw [inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- An entire projective map into the exact power target whose
directional error is the shortest-shell cosine sum up to O(exp(-Bq)). -/
theorem estimate [Nonempty ι] (b : Basis ι ℝ (Source n)) (B : ι → ι → ℤ)
    (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) (hs : ∀ r, r ∈ s ↔ ‖point b r‖ ^ 2 = μ)
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∃ f : Source n → Projectivization ℂ (Source (q ^ n)),
      (∀ x, HasHolomorphicLiftAt f x) ∧ ∀ x u : Source n, ‖u‖ ≤ 1 →
      let e := Real.exp (-(π * μ / 2) * (q : ℝ))
      |projectiveDirectionalMetric f x u - ‖u‖ ^ 2 -
        ∑ r ∈ s, (-π * (q : ℝ) * e * (chi q B r).re) *
          Real.cos (2 * π * q * (⟪point b r, (√(q : ℝ))⁻¹ • x⟫_ℂ).im) *
          ‖⟪point b r,u⟫_ℂ‖ ^ 2| ≤ C * e := by
  obtain ⟨C,hC,ht⟩ := QuadraticTail.log_second b B hμ hmin s hs
  obtain ⟨_,_,hv⟩ := PolarizedEstimates.eventual_estimates B hμ hmin
  refine ⟨C / (2 * π), by positivity, ?_⟩
  filter_upwards [ht,hv,eventually_gt_atTop (0 : ℕ)] with q he hd hq
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨F,hF,h0,hlog,_⟩ := PolarizedCompetitors.automorphic_lift b hB hvol hq hd.2.1
  obtain ⟨f,hf,htrace⟩ := rescale hqp hF h0 hlog
  refine ⟨f,hf,?_⟩
  intro x u hu e
  let y := (√(q : ℝ))⁻¹ • x
  have hI : ‖Complex.I • u‖ ≤ 1 := by simpa [norm_smul] using hu
  have h := (abs_add_le _ _).trans (add_le_add (he y u hu) (he y (Complex.I • u) hI))
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib] at h
  apply divide hqp
  rw [← htrace, Finset.mul_sum]
  simp_rw [split_mode] at h
  exact h

end
end SedenionicHopf.QuadraticDirectional
